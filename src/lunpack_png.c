/**
 * lunpack_png.c -- extract a valid PNG from an encrypted Luna/AIMS packfile
 *
 * Derived from lunpack.c (written 2012-11-21 by K):
 *   Packfile format resembles the classic Quake PACK format: 8-byte header,
 *   list of 80-byte file entries, then file data blobs. Each encrypted blob
 *   begins with an 8-byte "LZSS" header ("LZSS" + uint32 declared size) which
 *   is skipped before the Blowfish-encrypted payload begins.
 *
 *   The Blowfish engine below is a 32-bit (uint32_t) port of blowfish.c
 *   (Copyright (C) 1997 Paul Kocher, LGPL 2.1), with the tables generated
 *   byte-exact from that file into blowfish_tables.h. The original lunpack.c
 *   decrypt loop (sizeof(unsigned long), no zeroing) is unsafe on 64-bit
 *   Linux, and blowfish.c's internal arithmetic on 64-bit longs would corrupt
 *   S-box byte selection, so this port replaces both.
 *
 * This version:
 *   - extracts the FIRST .png entry in index order from the packfile,
 *   - decrypts its payload with the 56-byte key in thmj3g.key (recovered
 *     from lcps.exe: hard-coded blob referenced by its LunaLzss.cpp loader),
 *   - truncates decrypted data to the declared size from the LZSS header
 *     (trailing block padding excluded),
 *   - validates the PNG (signature, chunk CRC32s, IHDR sanity, IDAT inflate
 *     and raw-size check incl. Adam7 interlace) BEFORE writing, so the
 *     output PNG is guaranteed structurally valid,
 *   - writes exactly one file: <outputfolder>/<entryname>.
 *
 * Usage:   lunpack_png [packfile [keyfile]]
 *          defaults:                lcps.p   thmj3g.key
 * Example: lunpack_png lcps.p
 * Output:  lcps/GFX/EF_LVUP_LONGFONT.PNG   (first PNG in lcps.p)
 *
 * Compile: gcc -O2 -Wall -o lunpack_png lunpack_png.c -lz
 **/

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <sys/stat.h>
#include <unistd.h>
#include <libgen.h>
#include <errno.h>

#include <zlib.h> /* crc32() and inflate() for PNG validation */

#ifndef MAX_PATH
#define MAX_PATH 260
#endif

/*******************************************************************************
 * Blowfish context: 32-bit port of blowfish.c (C) 1997 Paul Kocher, LGPL 2.1.
 * All arithmetic below is deliberately confined to uint32_t so the cipher
 * produces identical results on 32- and 64-bit hosts.
 ******************************************************************************/
#include "blowfish_tables.h"

typedef struct {
    uint32_t P[18];
    uint32_t S[4][256];
} BLOWFISH_CTX;

#define BF_N 16

/** A Few Globals **/
FILE *packfile, *outputfile; // file handles, of course
char *buff; // buffer used for reading file data from the packfile
uint32_t expected_magic = 0x4B434150; // "PACK" in little-endian form

char packname[MAX_PATH + 1], outputfolder[MAX_PATH + 1]; // file/path strings
char keyname[MAX_PATH + 1];                              // keyfile path
unsigned char blowfish_key[56];

BLOWFISH_CTX cipher;

/** Structs **/
#pragma pack(1)
typedef struct {
    uint32_t magic;     // "PACK", just the way id used to make em
    uint32_t itemcount; // number of items contained in this packfile
} packheader;

#pragma pack(1)
typedef struct {
    char name[64];       // name of file
    uint32_t crc32_name; // crc32 of the name field
    uint32_t crc32_data; // crc32 of the actual data
    uint32_t start;      // offset in packfile where this file begins
    uint32_t length;     // length of file in bytes
} packitem;

/* Little-endian helpers (the packfile and Blowfish blocks are LE on disk). */
static uint32_t rd32le(const unsigned char *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
/* PNG chunk fields are big-endian (network byte order). */
static uint32_t rd32be(const unsigned char *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}
static void wr32le(unsigned char *p, uint32_t v) {
    p[0] = v & 0xFF;
    p[1] = (v >> 8) & 0xFF;
    p[2] = (v >> 16) & 0xFF;
    p[3] = (v >> 24) & 0xFF;
}

/*******************************************************************************
 * Blowfish: 32-bit port of blowfish.c (C) 1997 Paul Kocher, LGPL 2.1.
 * All arithmetic deliberately confined to uint32_t so the cipher produces
 * identical results on 32- and 64-bit hosts.
 ******************************************************************************/

static uint32_t BF_F(const BLOWFISH_CTX *ctx, uint32_t x) {
    uint32_t a, b, c, d, y;

    d = x & 0xFF;
    c = (x >> 8) & 0xFF;
    b = (x >> 16) & 0xFF;
    a = (x >> 24) & 0xFF;

    y = ctx->S[0][a] + ctx->S[1][b];
    y = y ^ ctx->S[2][c];
    y = y + ctx->S[3][d];

    return y;
}

void Blowfish_Encrypt(BLOWFISH_CTX *ctx, uint32_t *xl, uint32_t *xr) {
    uint32_t Xl = *xl, Xr = *xr, temp;
    int i;

    for (i = 0; i < BF_N; ++i) {
        Xl = Xl ^ ctx->P[i];
        Xr = BF_F(ctx, Xl) ^ Xr;

        temp = Xl;
        Xl = Xr;
        Xr = temp;
    }

    temp = Xl;
    Xl = Xr;
    Xr = temp;

    Xr = Xr ^ ctx->P[BF_N];
    Xl = Xl ^ ctx->P[BF_N + 1];

    *xl = Xl;
    *xr = Xr;
}

void Blowfish_Decrypt(BLOWFISH_CTX *ctx, uint32_t *xl, uint32_t *xr) {
    uint32_t Xl = *xl, Xr = *xr, temp;
    int i;

    for (i = BF_N + 1; i > 1; --i) {
        Xl = Xl ^ ctx->P[i];
        Xr = BF_F(ctx, Xl) ^ Xr;

        /* Exchange Xl and Xr */
        temp = Xl;
        Xl = Xr;
        Xr = temp;
    }

    /* Exchange Xl and Xr */
    temp = Xl;
    Xl = Xr;
    Xr = temp;

    Xr = Xr ^ ctx->P[1];
    Xl = Xl ^ ctx->P[0];

    *xl = Xl;
    *xr = Xr;
}

void Blowfish_Init(BLOWFISH_CTX *ctx, unsigned char *key, int keyLen) {
    int i, j, k;
    uint32_t data, datal, datar;

    for (i = 0; i < 4; i++) {
        for (j = 0; j < 256; j++)
            ctx->S[i][j] = ORIG_S[i][j];
    }

    j = 0;
    for (i = 0; i < BF_N + 2; ++i) {
        data = 0x00000000;
        for (k = 0; k < 4; ++k) {
            data = (data << 8) | key[j];
            j = j + 1;
            if (j >= keyLen)
                j = 0;
        }
        ctx->P[i] = ORIG_P[i] ^ data;
    }

    datal = 0x00000000;
    datar = 0x00000000;

    for (i = 0; i < BF_N + 2; i += 2) {
        Blowfish_Encrypt(ctx, &datal, &datar);
        ctx->P[i] = datal;
        ctx->P[i + 1] = datar;
    }

    for (i = 0; i < 4; ++i) {
        for (j = 0; j < 256; j += 2) {
            Blowfish_Encrypt(ctx, &datal, &datar);
            ctx->S[i][j] = datal;
            ctx->S[i][j + 1] = datar;
        }
    }
}

/* Decrypts one ECB block (8 bytes) in place, loading halves little-endian,
 * exactly like the console/game and the original 32-bit lunpack.exe do. */
static void decrypt_block_ecb(unsigned char *blk8) {
    uint32_t L = rd32le(blk8), R = rd32le(blk8 + 4);

    Blowfish_Decrypt(&cipher, &L, &R);

    wr32le(blk8, L);
    wr32le(blk8 + 4, R);
}

/* Decrypts the first n bytes (n = k*8 + remainder) of buf in place. The
 * remainder-tail (if any) is left untouched, since it cannot form a block. */
static void decrypt_blowfish_ecb(unsigned char *buf, size_t n) {
    size_t blocks = n / 8, i;

    for (i = 0; i < blocks; ++i)
        decrypt_block_ecb(&buf[i * 8]);
}

/** Functions **/

/* Takes a path, strips the filename using dirname(), and creates directories
 * from the top down.
 * Similar to mkdir -p
 */
void prepare_directory_tree(char *file) {
    // duplicate...
    char path[MAX_PATH + 1], built_path[MAX_PATH + 1];
    char *tokensplit;
    strncpy(path, file, MAX_PATH);
    path[MAX_PATH] = '\0';
    dirname(path);

    // ...and split
    tokensplit = strtok(path, "/");
    strcpy(built_path, ".");
    while (tokensplit != NULL) {
        strcat(built_path, "/");
        strcat(built_path, tokensplit);
        mkdir(built_path, 0755);

        tokensplit = strtok(NULL, "/");
    }
}

/* Replace instances of old_char with new_char in str.
 * Similar to s/old_char/new_char/g
 */
void substitute_chars(char *str, int old_char, int new_char) {
    char *test = strchr(str, old_char);

    while (test) {
        *test = (char) new_char;
        test++;
        test = strchr(test, old_char);
    }
}

/* Ensure we actually have a handle for the packfile, exit if not.
 * Used at the start of any function that relies on the packfile.
 */
void check_handle() {
    if (packfile == NULL) {
        printf("FATAL: packfile handle not defined.\n");
        exit(EXIT_FAILURE);
    }
}

/* Checks to make sure the magic bytes of the packfile match "PACK".
 */
void check_magic() {
    check_handle();

    packheader head;

    rewind(packfile);
    fread(&head, sizeof(head), 1, packfile);
    if (head.magic != expected_magic) {
        printf("ERROR: packfile magic bytes do not match 'PACK'\n");
        exit(EXIT_FAILURE);
    }
}

/* Returns size of packfile in bytes.
 */
size_t get_filesize() {
    check_handle();

    fseek(packfile, 0, SEEK_END);
    return (size_t) ftell(packfile);
}

/* Returns the number of files inside the packfile. Uses the value at 0x04.
 */
uint32_t get_itemcount() {
    check_handle();

    rewind(packfile);
    packheader head;
    fread(&head, sizeof(head), 1, packfile);

    return head.itemcount;
}

/* Case-insensitive check for ".png" name suffix. Name is not guaranteed to
 * be NUL-terminated within its 64-byte field. */
static int name_is_png(const char *name) {
    char buf[65];
    size_t len;

    memcpy(buf, name, 64);
    buf[64] = '\0';
    len = strlen(buf);
    if (len < 4)
        return 0;
    return (tolower((unsigned char)buf[len-4]) == '.' &&
            tolower((unsigned char)buf[len-3]) == 'p' &&
            tolower((unsigned char)buf[len-2]) == 'n' &&
            tolower((unsigned char)buf[len-1]) == 'g');
}

/* Sanity-check the IHDR fields of a PNG (spec section 11.2.2). */
static int ihdr_ok(const unsigned char *d, uint32_t len,
                   uint32_t *w, uint32_t *h,
                   int *depth, int *ctype, int *interlace) {
    if (len != 13)
        return 0;
    *w = rd32be(d);
    *h = rd32be(d + 4);
    *depth = d[8];
    *ctype = d[9];
    *interlace = d[12];

    if (d[10] != 0 || d[11] != 0)          /* compression, filter method */
        return 0;
    if (*interlace > 1)
        return 0;
    if (*w == 0 || *h == 0)
        return 0;
    if (~*w == 0 || ~*h == 0)              /* refuse 2^32-1 sizes */
        return 0;
    /* depth */
    if (*depth != 1 && *depth != 2 && *depth != 4 &&
        *depth != 8 && *depth != 16)
        return 0;
    /* color type and its allowed depths */
    switch (*ctype) {
    case 0: return (*depth == 1 || *depth == 2 || *depth == 4 ||
                    *depth == 8 || *depth == 16);
    case 2: case 4: case 6: return (*depth == 8 || *depth == 16);
    case 3: return (*depth == 1 || *depth == 2 || *depth == 4 ||
                    *depth == 8);
    default: return 0;
    }
}

/* Adam7 pass geometry helpers. */
static const int ADAM7_IX[7] = {0, 4, 0, 2, 0, 1, 0};
static const int ADAM7_DX[7] = {8, 8, 4, 4, 2, 2, 1};
static const int ADAM7_IY[7] = {0, 0, 4, 0, 2, 0, 1};
static const int ADAM7_DY[7] = {8, 8, 8, 4, 4, 2, 2};

/* Expected size of the raw decompressed image data, per PNG spec. */
static size_t expected_raw_size(uint32_t w, uint32_t h, int depth, int ctype, int interlace) {
    static const int channels_tab[7] = {0, 0, 3, 1, 2, 0, 4};
    int channels = channels_tab[ctype];
    uint64_t bits_per_pixel = (uint64_t)channels * depth;
    size_t total = 0;

    if (interlace == 0) {
        /* each scanline: filter byte + ceil(width * bpp / 8) */
        total = (size_t)((uint64_t)h * (1 + (( (uint64_t)w * bits_per_pixel + 7) / 8)));
    } else {
        int p;
        for (p = 0; p < 7; ++p) {
            uint64_t pw = (w > (uint32_t)ADAM7_IX[p])
                          ? (w - ADAM7_IX[p] + ADAM7_DX[p] - 1) / ADAM7_DX[p] : 0;
            uint64_t ph = (h > (uint32_t)ADAM7_IY[p])
                          ? (h - ADAM7_IY[p] + ADAM7_DY[p] - 1) / ADAM7_DY[p] : 0;
            if (pw == 0 || ph == 0)
                continue;
            total += (size_t)(ph * (1 + ((pw * bits_per_pixel + 7) / 8)));
        }
    }
    return total;
}

/* Validate a PNG buffer thoroughly:
 *   - signature,
 *   - chunk structure (lengths, CRC32 of type+data for EVERY chunk),
 *   - IHDR first, exactly 13 bytes, sane fields; IEND last, length 0,
 *   - IDAT chunks consecutive; PLTE required before IDAT for palette images,
 *   - full zlib inflate of all IDAT data, plus exact raw-size match.
 * Returns 1 when the PNG is valid, 0 otherwise. On OK, fills out params.
 */
int validate_png(const unsigned char *data, size_t len,
                 uint32_t *out_w, uint32_t *out_h, int *out_depth,
                 int *out_ctype, int *out_interlace,
                 char *err, size_t errlen) {
    static const unsigned char PNG_SIG[8] =
        {0x89, 'P', 'N', 'G', 0x0D, 0x0A, 0x1A, 0x0A};

    size_t off, idat_have = 0;
    unsigned char *idat = NULL;
    uint32_t i_w = 0, i_h = 0, w = 0, h = 0;
    int depth = 0, ctype = 0, interlace = 0;
    int seen_ihdr = 0, seen_plte = 0, seen_idat = 0, seen_iend = 0, after_idat_other = 0;
    uLong crc;
    uLongf raw_len = 0;
    unsigned char *raw = NULL;
    int ok = 0;

#define SET_ERR(...) do { snprintf(err, errlen, __VA_ARGS__); goto done; } while (0)

    if (len < 8 || memcmp(data, PNG_SIG, 8) != 0)
        SET_ERR("bad PNG signature");

    off = 8;
    while (off < len) {
        const unsigned char *clen_p;
        uint32_t clen;
        char ctype_str[5];
        int is_idat, is_ihdr, is_plte, is_iend;

        if (len - off < 8)
            SET_ERR("truncated chunk header");
        clen_p = data + off;
        clen = rd32be(clen_p);
        memcpy(ctype_str, clen_p + 4, 4);
        ctype_str[4] = '\0';
        if (off + 12 + (uint64_t)clen > len) /* overflow-safe since len < 2GB */
            SET_ERR("chunk '%s' length %u overruns buffer", ctype_str, (unsigned)clen);

        is_ihdr = memcmp(ctype_str, "IHDR", 4) == 0;
        is_plte = memcmp(ctype_str, "PLTE", 4) == 0;
        is_idat = memcmp(ctype_str, "IDAT", 4) == 0;
        is_iend = memcmp(ctype_str, "IEND", 4) == 0;

        /* CRC32 over chunk type and data */
        crc = crc32(0L, Z_NULL, 0);
        crc = crc32(crc, data + off + 4, clen + 4);
        if (crc != rd32be(data + off + 8 + clen))
            SET_ERR("chunk '%s' CRC mismatch", ctype_str);

        if (is_ihdr) {
            if (seen_ihdr)
                SET_ERR("duplicate IHDR");
            if (off != 8)
                SET_ERR("IHDR is not the first chunk");
            if (!ihdr_ok(data + off + 8, clen, &w, &h, &depth, &ctype, &interlace))
                SET_ERR("IHDR fields invalid");
            seen_ihdr = 1;
        } else if (!seen_ihdr) {
            SET_ERR("chunk '%s' appears before IHDR", ctype_str);
        } else {
            if (is_iend) {
                if (clen != 0)
                    SET_ERR("IEND carries data");
                if (off + 12 + (uint64_t)clen != len)
                    SET_ERR("IEND is not the final chunk (trailing bytes)");
                seen_iend = 1;
            } else if (is_plte) {
                if (seen_idat)
                    SET_ERR("PLTE after IDAT");
                if (seen_plte)
                    SET_ERR("duplicate PLTE");
                if (ctype != 3 && ctype != 2 && ctype != 6)
                    SET_ERR("PLTE in image with color type %d", ctype);
                if (clen % 3 != 0 || clen > 768 || clen == 0)
                    SET_ERR("PLTE length %u invalid", (unsigned)clen);
                seen_plte = 1;
            } else if (is_idat) {
                if (!seen_plte && ctype == 3)
                    SET_ERR("palette image without PLTE before IDAT");
                if (seen_iend)
                    SET_ERR("IDAT after IEND");
                if (after_idat_other)
                    SET_ERR("IDAT chunks are not consecutive");
                seen_idat = 1;
                idat_have += clen;
            } else if (seen_idat) {
                /* ancillary/critical chunk between IDATs? */
                after_idat_other = 1;
            }
        }

        off += 12 + clen;
    }

    if (!seen_ihdr) SET_ERR("missing IHDR");
    if (!seen_idat) SET_ERR("missing IDAT (empty image disallowed)");
    if (!seen_iend) SET_ERR("missing IEND");

    /* Full decompression of the IDAT stream */
    if (idat_have == 0)
        SET_ERR("IDAT data empty");
    idat = (unsigned char *) malloc(idat_have);
    if (idat == NULL)
        SET_ERR("out of memory for IDAT");

    {
        size_t co = 8, io = 0;
        while (co < len) {
            uint32_t clen = rd32be(data + co);
            const unsigned char *tp = data + co + 4;
            if (memcmp(tp, "IDAT", 4) == 0) {
                memcpy(idat + io, data + co + 8, clen);
                io += clen;
            }
            co += 12 + clen;
        }
    }

    raw_len = expected_raw_size(w, h, depth, ctype, interlace);
    if (raw_len == 0)
        SET_ERR("computed raw size is zero");
    raw = (unsigned char *) malloc(raw_len);
    if (raw == NULL)
        SET_ERR("out of memory for raw image");

    {
        z_stream zs;
        int zrc;
        memset(&zs, 0, sizeof(zs));
        zs.next_in = idat;
        zs.avail_in = (uInt) idat_have; /* idat < 4GB in a single packfile */
        zs.next_out = raw;
        zs.avail_out = (uInt) raw_len;
        if (inflateInit(&zs) != Z_OK) {
            SET_ERR("inflateInit failed");
        } else {
            zrc = inflate(&zs, Z_FINISH);
            if (zrc == Z_BUF_ERROR)
                SET_ERR("zlib stream produced less data than the raw image needs");
            else if (zrc != Z_STREAM_END)
                SET_ERR("inflate failed: %s", zs.msg ? zs.msg : "zlib error");
            else if ((size_t)zs.total_out != raw_len)
                SET_ERR("raw image size %lu != expected %lu",
                        (unsigned long)zs.total_out, (unsigned long)raw_len);
            else
                ok = 1; /* structurally valid and fully decodable */
            inflateEnd(&zs);
        }
    }

    i_w = w; i_h = h;

done:
    free(raw);
    free(idat);
    if (ok) {
        *out_w = i_w;
        *out_h = i_h;
        *out_depth = depth;
        *out_ctype = ctype;
        *out_interlace = interlace;
    }
    return ok;
#undef SET_ERR
}

/* Seeks to and verifies the 8-byte LZSS header of an encrypted blob.
 * Returns declared plain size, fills *payload_len_out (encrypted length).
 * Exits on failure. */
static uint32_t read_lzss_header(const packitem *p, size_t *payload_len_out) {
    unsigned char hdr[8];
    uint32_t declared;

    if (p->length < 8) {
        printf("  - ERROR: entry length too small for LZSS header.\n");
        exit(EXIT_FAILURE);
    }
    fseek(packfile, p->start, SEEK_SET);
    fread(hdr, 1, 8, packfile);

    if (hdr[0] != 'L' || hdr[1] != 'Z' || hdr[2] != 'S' || hdr[3] != 'S') {
        printf("  - ERROR: blob magic is not 'LZSS' (%02x %02x %02x %02x).\n",
               hdr[0], hdr[1], hdr[2], hdr[3]);
        exit(EXIT_FAILURE);
    }

    declared = rd32le(hdr + 4);
    *payload_len_out = p->length - 8;
    return declared;
}

/* Extracts the first PNG in index order, decrypts, validates, writes it.
 * Returns 0 on success. */
int extract_first_png() {
    check_handle();

    printf("Packfile size: %d bytes (%d MB)\n",
           (int) get_filesize(), (int) (get_filesize() / 1024 / 1024));

    uint32_t itemcount = get_itemcount();
    printf("%d (0x%04x) items in packfile.\n\n", itemcount, itemcount);

    packitem files[itemcount]; // list of file entries

    // populate list of items
    uint32_t i;
    for (i = 0; i < itemcount; ++i) {
        packitem p;
        if (fread(&p, sizeof(p), 1, packfile) != 1) {
            printf("ERROR: could not read entry %u.\n", i);
            exit(EXIT_FAILURE);
        }
        files[i] = p;
    }

    // find the first PNG
    int found = 0;
    for (i = 0; i < itemcount; ++i) {
        if (name_is_png(files[i].name)) {
            found = 1;
            break;
        }
    }
    if (!found) {
        printf("ERROR: no .png entry found in packfile.\n");
        return EXIT_FAILURE;
    }

    printf("First PNG entry: [%u] %s\n", i, files[i].name);
    printf("  - at packfile offset 0x%08x, length %u (0x%x) bytes incl. LZSS header\n\n",
           files[i].start, files[i].length, files[i].length);

    /* read LZSS header: declared plain size and encrypted payload length */
    size_t payload_len;
    uint32_t declared = read_lzss_header(&files[i], &payload_len);
    printf("  - LZSS header OK; declared plaintext size %u (0x%x), payload %d (0x%x)\n",
           declared, declared, (int)payload_len, (int)payload_len);

    if (declared > payload_len) {
        printf("  - ERROR: declared size exceeds stored payload;\n    packfile truncated?\n");
        return EXIT_FAILURE;
    }

    /* round up declared to block size for the decrypt step, like the game's
     * FUN_00466fb0 allocator does (decrypt whole trailing padding block too) */
    size_t blocks_len = ((size_t)declared + 7) / 8 * 8;
    if (blocks_len > payload_len) {
        printf("  - ERROR: no padded block area for declared size.\n");
        return EXIT_FAILURE;
    }

    /* read and decrypt payload */
    buff = (char *) malloc(blocks_len);
    if (buff == NULL) {
        printf("ERROR: out of memory.\n");
        return EXIT_FAILURE;
    }
    size_t result = fread(buff, 1, blocks_len, packfile);
    if (result != blocks_len) {
        printf("  - WARNING: Expected %d bytes, only read %d bytes.\n",
               (int)blocks_len, (int)result);
    }

    decrypt_blowfish_ecb((unsigned char *) buff, blocks_len);

    /* plaintext is the first declared bytes (padding cut off) */
    size_t plain_len = declared;

    /* cross-check the packfile's stored data CRC */
    {
        uLong crc = crc32(0L, Z_NULL, 0);
        crc = crc32(crc, (const Bytef *)buff, (uInt)plain_len);
        printf("  - CRC32 of decrypted data: %08lx (index says %08x) %s\n",
               (unsigned long)crc, files[i].crc32_data,
               (uint32_t)crc == files[i].crc32_data ? "-- MATCH" : "");
    }

    /* validate the PNG before writing it anywhere */
    {
        uint32_t w, h;
        int depth, ctype, interlace;
        char err[256];
        static const char *ct_name[] = {"grayscale", "truecolor RGB",
                                        "palette", "grayscale+alpha", "?", "?", "RGBA"};
        if (!validate_png((const unsigned char *) buff, plain_len,
                          &w, &h, &depth, &ctype, &interlace,
                          err, sizeof(err))) {
            printf("  - PNG VALIDATION FAILED: %s\n", err);
            printf("  - The decrypted stream is not a valid PNG; aborting.\n");
            return EXIT_FAILURE;
        }
        printf("  - PNG validation passed: %ux%u, %d-bit %s%s\n",
               w, h, depth,
               (ctype >= 0 && ctype <= 6) ? ct_name[ctype] : "?",
               interlace ? ", Adam7 interlaced" : "");
    }

    /* write out exactly one file */
    substitute_chars(files[i].name, '\\', '/'); // packfile uses \ for its path separator, change to /
    char outputname[MAX_PATH + 1];
    strncpy(outputname, outputfolder, MAX_PATH);
    outputname[MAX_PATH] = '\0';
    strcat(outputname, "/");
    strcat(outputname, files[i].name);

    prepare_directory_tree(outputname);

    printf("  - Writing %d (0x%x) bytes to %s...\n",
           (int)plain_len, (int)plain_len, outputname);

    outputfile = fopen(outputname, "wb");
    if (outputfile == NULL) {
        perror("  - ERROR: ");
        return EXIT_FAILURE;
    }
    if (fwrite(buff, 1, plain_len, outputfile) != plain_len) {
        perror("  - ERROR writing PNG: ");
        fclose(outputfile);
        return EXIT_FAILURE;
    }
    fclose(outputfile);
    outputfile = NULL;

    printf("Done. PNG extracted successfully.\n");
    return EXIT_SUCCESS;
}

/* Main, of course. Checks arguments, sets up paths and handles, etc.
 */
int main(int argc, char *argv[]) {
    if (argc > 3) {
        printf("lunpack_png: Extracts the first PNG from an encrypted packfile.\n");
        printf("Usage: lunpack_png [packfile [keyfile]] \n\n");
        printf("defaults: packfile = lcps.p, keyfile = thmj3g.key\n");
        printf("Extracts the first .png entry, Blowfish-decrypts it with the\n");
        printf("56-byte key, validates it as a PNG and writes it under the\n");
        printf("output folder derived from the packfile name.\n");
        return EXIT_FAILURE;
    }

    strcpy(packname, argc >= 2 ? argv[1] : "lcps.p");
    strcpy(keyname, argc >= 3 ? argv[2] : "thmj3g.key");

    if ((packfile = fopen(packname, "rb")) == NULL) {
        printf("ERROR: %s could not be read or does not exist.\n", packname);
        return EXIT_FAILURE;
    }

    get_itemcount();
    check_magic();

    strcpy(outputfolder, packname);
    strtok(outputfolder, "."); // split off before first .

    /* initialize Blowfish with the 56-byte key file */
    FILE *keyfile;
    keyfile = fopen(keyname, "rb");
    if (keyfile == NULL) {
        perror("  - KEYFILE ERROR: ");
        exit(EXIT_FAILURE);
    }
    if (fread(blowfish_key, sizeof(unsigned char), 56, keyfile) != 56) {
        printf("ERROR: keyfile %s does not contain 56 bytes.\n", keyname);
        fclose(keyfile);
        exit(EXIT_FAILURE);
    }
    fclose(keyfile);

    Blowfish_Init(&cipher, blowfish_key, 56);
    printf("Blowfish initialized with %d-byte key from %s.\n\n", 56, keyname);

    if (errno == EACCES) {
        printf("ERROR: Could not create output folder %s.\n", outputfolder);
        return EXIT_FAILURE;
    }

    printf("Extracting first PNG from %s into %s/\n\n", packname, outputfolder);
    int rc = extract_first_png();
    fclose(packfile);

    return rc;
}
