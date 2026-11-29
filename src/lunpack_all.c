/**
 * lunpack_all.c -- unpacker for packfile format used by Luna and AIMS,
 * evolved from lunpack.c (written 2012-11-21 by K) and lununpack_png.c.
 *
 * Like the original lunpack.c, this extracts ALL files within the given
 * packfile, preserving directory structure. Unlike the original:
 *   - files are Blowfish-decrypteted with the 56-byte key from thmj3g.key
 *     (the key recovered from lcps.exe, used by its LunaLzss.cpp loader),
 *   - each blob's 8-byte "LZSS" header (magic + uint32 declared size) is
 *     removed and the plaintext is truncated to the declared size, exactly
 *     like the game's loader (memcpy(param_2, _Src, _Size)),
 *   - .png files are additionally validated (signature, chunk CRC32s, IHDR
 *     sanity, full IDAT inflate + raw-size check) and bad ones are flagged,
 *   - the Blowfish code is a 32-bit (uint32_t) port of blowfish.c
 *     (Copyright (C) 1997 Paul Kocher, LGPL 2.1), with tables generated
 *     byte-exact into blowfish_tables.h, so it is correct on both 32- and
 *     64-bit hosts (the original's unsigned-long loop is not).
 *
 * Usage:   lunpack_all [packfile [keyfile]]
 *          defaults:                     lcps.p   thmj3g.key
 * Example: lunpack_all lcps.p
 * Output:  all files extracted under lcps/ (or lcps-music/ for .mus packs).
 *
 * Compile: gcc -O2 -Wall -Wextra -o lunpack_all lunpack_all.c -lz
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
#include <iconv.h>   /* Shift-JIS -> UTF-8 name repair (glibc's iconv, no extra lib) */

#include <zlib.h> /* crc32() and inflate() for PNG validation */

#include "blowfish_tables.h"

#ifndef MAX_PATH
#define MAX_PATH 260
#endif

/* Generous path buffer: a 64-byte Shift-JIS name can grow to ~192 bytes
 * of UTF-8, plus folders, plus collision suffixes. */
#define PATH_BUF 1024

/* Cumulative statistics reported at the end. */
static uint32_t stat_total = 0, stat_written = 0, stat_png_valid = 0,
                 stat_png_invalid = 0, stat_weird = 0,
                 stat_names_fixed = 0, stat_name_dupes = 0;
static unsigned long long stat_bytes = 0;

/*******************************************************************************
 * Blowfish context: 32-bit port of blowfish.c (C) 1997 Paul Kocher, LGPL 2.1.
 * All arithmetic below is deliberately confined to uint32_t so the cipher
 * produces identical results on 32- and 64-bit hosts.
 ******************************************************************************/
typedef struct {
    uint32_t P[18];
    uint32_t S[4][256];
} BLOWFISH_CTX;

#define BF_N 16

/** A Few Globals **/
FILE *packfile, *outputfile; // file handles, of course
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

/** Function prototypes (shared Blowfish engine). **/
void Blowfish_Init(BLOWFISH_CTX *ctx, unsigned char *key, int keyLen);
void Blowfish_Encrypt(BLOWFISH_CTX *ctx, uint32_t *xl, uint32_t *xr);
void Blowfish_Decrypt(BLOWFISH_CTX *ctx, uint32_t *xl, uint32_t *xr);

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
 * Blowfish engine.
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

/** Shared helper functions (same behavior as the original lunpack.c). **/

/* Takes a path, strips the filename using dirname(), and creates directories
 * from the top down.
 */
void prepare_directory_tree(char *file) {
    char path[PATH_BUF], built_path[PATH_BUF];
    char *tokensplit;
    strncpy(path, file, PATH_BUF - 1);
    path[PATH_BUF - 1] = '\0';
    dirname(path);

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
 */
void substitute_chars(char *str, int old_char, int new_char) {
    char *test;

    while ((test = strchr(str, old_char)) != NULL) {
        *test = (char) new_char;
        test++;
    }
}

/*******************************************************************************
 * Filename repair. Packfile names are Shift-JIS (this is a Japanese game).
 * Some contain control characters and Windows-invalid characters, and they
 * look like garbage (or fail outright) on UTF-8 systems. The pipeline is:
 *   [1] Shift-JIS -> UTF-8 conversion when bytes are not already valid UTF-8,
 *   [2] replacement of characters that are invalid in Windows filenames
 *       (control chars 0x00-0x1F, 0x7F, '<', '>', ':', '"', '|', '?', '*'),
 *       since the game's original environment is Windows,
 *   [3] stripping of trailing '.' and ' ' per path component,
 *   [4] DOS reserved device names (CON, PRN, NUL, COM1-9, LPT1-9, ...)
 *       get a '_' prefix,
 *   [5] de-duplication so two entries never map to the same path.
 ******************************************************************************/

static int utf8_valid(const char *s, size_t len) {
    size_t i = 0;

    while (i < len) {
        unsigned char c = (unsigned char) s[i];
        if (c < 0x80) {
            i++;
            continue;
        }
        int cont, vi;
        uint32_t cp;
        if ((c & 0xE0) == 0xC0) { cont = 1; vi = c & 0x1F; }
        else if ((c & 0xF0) == 0xE0) { cont = 2; vi = c & 0x0F; }
        else if ((c & 0xF8) == 0xF0) { cont = 3; vi = c & 0x07; }
        else return 0;
        if (i + (size_t)cont >= len)
            return 0;
        for (int k = 1; k <= cont; ++k) {
            unsigned char cc = (unsigned char) s[i + k];
            if ((cc & 0xC0) != 0x80)
                return 0;
        }
        /* reject overlong encodings, surrogates, out-of-range */
        cp = vi;
        for (int k = 1; k <= cont; ++k)
            cp = (cp << 6) | ((uint32_t)(unsigned char)s[i + k] & 0x3F);
        if (cont == 1 && cp < 0x80) return 0;
        if (cont == 2 && cp < 0x800) return 0;
        if (cont == 3 && cp < 0x10000) return 0;
        if (cp >= 0xD800 && cp <= 0xDFFF) return 0;
        if (cp > 0x10FFFF) return 0;
        i += (size_t)cont + 1;
    }
    return 1;
}

/* Converts src (Shift-JIS/CP932) into UTF-8, writing at most dstsz-1 bytes.
 * Returns 1 on success, 0 when iconv is unavailable or the text is not
 * shiftable cleanly. Unconvertible bytes are dropped. */
static int sjis_to_utf8(char *dst, size_t dstsz, const char *src) {
    iconv_t cd;
    char inbuf_static[66];
    size_t srclen;
    char *out, *outp, *inp;
    size_t outleft, inleft, r;
    int ok = 0;

    if (dstsz == 0)
        return 0;
    dst[0] = '\0';
    srclen = strlen(src);
    if (srclen == 0)
        return 0;
    if (srclen > sizeof(inbuf_static))
        return 0;
    memcpy(inbuf_static, src, srclen);

    /* CP932 (Windows Shift-JIS incl. NEC/IBM extensions), then base SJIS */
    cd = iconv_open("UTF-8//IGNORE", "CP932");
    if (cd == (iconv_t) -1)
        cd = iconv_open("UTF-8//IGNORE", "SHIFT_JIS");
    if (cd == (iconv_t) -1)
        return 0;

    out = (char *) malloc(dstsz);
    if (out == NULL) {
        iconv_close(cd);
        return 0;
    }
    inp = inbuf_static;
    inleft = srclen;
    outp = out;
    outleft = dstsz - 1;

    r = iconv(cd, &inp, &inleft, &outp, &outleft);
    if (r != (size_t) -1) {
        ok = 1; /* whole text converted */
    } else if (errno == E2BIG) {
        ok = 0; /* would overflow target; caller keeps the original bytes */
    } else {
        /* EILSEQ/EINVAL: partial conversion happened; accept if the result
         * is non-empty and proper UTF-8 */
        if (outp != out) {
            *outp = '\0';
            if (utf8_valid(out, (size_t) (outp - out)))
                ok = 1;
        }
    }
    iconv_close(cd);

    if (ok) {
        *outp = '\0';
        snprintf(dst, dstsz, "%s", out);
    }
    free(out);
    return ok;
}

/* Characters that are illegal in Windows filenames and toxic on any modern
 * filesystem: C0 controls, DEL, and '<', '>', ':', '"', '|', '?', '*'.
 * '/' is the POSIX separator and '\' is handled separately. */
static int is_bad_filename_char(unsigned char c) {
    if (c <= 0x1F || c == 0x7F)
        return 1;
    if (c < 0x80)
        return (c == '<' || c == '>' || c == ':' || c == '"' ||
                c == '|' || c == '?' || c == '*');
    return 0;
}

/* DOS/Windows reserved device names. */
static int is_reserved_dos_name(const char *comp) {
    static const char *reserved[] = {
        "CON", "PRN", "AUX", "NUL",
        "COM1","COM2","COM3","COM4","COM5","COM6","COM7","COM8","COM9",
        "LPT1","LPT2","LPT3","LPT4","LPT5","LPT6","LPT7","LPT8","LPT9",
        NULL
    };
    char base[16];
    size_t i;

    for (i = 0; i < sizeof(base) - 1 && comp[i] != '\0' && comp[i] != '.'; ++i)
        base[i] = (char) toupper((unsigned char) comp[i]);
    base[i] = '\0';
    if (i == 0)
        return 0;

    for (int j = 0; reserved[j] != NULL; ++j)
        if (strcmp(base, reserved[j]) == 0)
            return 1;
    return 0;
}

/* Full filename repair pipeline, going over '\'-separated components:
 * [1] Shift-JIS -> UTF-8 when bytes are not valid UTF-8 yet,
 * [2] illegal filename characters -> '_',
 * [3] trailing '.'/' ' and leading ' ' stripped per component,
 * [4] reserved device names prefixed with '_'.
 * Writes the repaired name into dst (size >= PATH_BUF); returns 1 when the
 * text changed. Separators are preserved for substitute_chars() to handle. */

static int sanitize_path_name(char *dst, size_t dstsz, const char *src) {
    char utf[PATH_BUF];
    char out[PATH_BUF];
    char piece[PATH_BUF];
    size_t olen = 0, plen = 0, changed = 0;
    const char *c;

    if (dstsz < PATH_BUF)
        return 0;
    dst[0] = '\0';

    if (utf8_valid(src, strlen(src))) {
        snprintf(utf, sizeof utf, "%s", src);   /* already UTF-8/ASCII */
    } else if (sjis_to_utf8(utf, sizeof utf, src)) {
        changed = 1;                             /* converted SJIS */
    } else {
        snprintf(utf, sizeof utf, "%s", src);    /* keep raw bytes as-is */
    }

    out[0] = '\0';
    c = utf;
    for (;;) {
        char ch = *c;

        if (ch == '\\' || ch == '\0') {
            size_t k, lead;

            /* [2] illegal characters */
            for (k = 0; k < plen; ++k) {
                if (is_bad_filename_char((unsigned char) piece[k])) {
                    piece[k] = '_';
                    changed = 1;
                }
            }
            /* [3] leading/trailing dots and spaces per component */
            while (plen > 0 && (piece[plen-1] == '.' || piece[plen-1] == ' ')) {
                piece[--plen] = '\0';
                changed = 1;
            }
            lead = 0;
            while (lead < plen && piece[lead] == ' ')
                ++lead;
            if (lead > 0) {
                memmove(piece, piece + lead, plen - lead + 1);
                changed = 1;
            }
            /* [4] reserved device names */
            if (is_reserved_dos_name(piece)) {
                memmove(piece + 1, piece, plen + 1);
                piece[0] = '_';
                changed = 1;
            }
            if (olen + plen + 2 >= sizeof out) {
                olen = 0; /* would overflow target; caller handles empty name */
                break;
            }
            memcpy(out + olen, piece, plen);
            olen += plen;
            if (ch == '\\') {
                out[olen++] = '\\';
                out[olen] = '\0';
            }
            plen = 0;
            if (ch == '\0')
                break;
            c++;
            continue;
        }
        if (plen + 1 < sizeof piece)
            piece[plen++] = ch;
        c++;
    }
    out[olen] = '\0';
    snprintf(dst, dstsz, "%s", out);

    return (int) changed;
}

/* ---- de-duplication: no two entries may end up at the same path ---- */
static char **used_names = NULL;
static size_t used_n = 0, used_cap = 0;

static int used_find(const char *n) {
    for (size_t i = 0; i < used_n; ++i)
        if (strcmp(used_names[i], n) == 0)
            return 1;
    return 0;
}

static void used_add(const char *n) {
    if (used_n == used_cap) {
        used_cap = used_cap ? used_cap * 2 : 64;
        used_names = (char **) realloc(used_names, used_cap * sizeof *used_names);
        if (used_names == NULL) {
            perror("FATAL: out of memory tracking names");
            exit(EXIT_FAILURE);
        }
    }
    used_names[used_n] = strdup(n);
    if (used_names[used_n] == NULL) {
        perror("FATAL: out of memory tracking names");
        exit(EXIT_FAILURE);
    }
    used_n++;
}

/* Inserts " (N)" before the last component's extension until the name is
 * unique among all written paths. */
static void make_unique_name(char *name, size_t namesz) {
    char base[PATH_BUF];
    size_t left, right;

    if (!used_find(name)) {
        used_add(name);
        return;
    }
    stat_name_dupes++; /* this name collided and will get " (N)" */
    snprintf(base, sizeof base, "%s", name);

    char *ins = strrchr(base, '.');
    char *lsep = strrchr(base, '/');
    if (ins == NULL || (lsep != NULL && ins < lsep))
        ins = base + strlen(base); /* no extension: append at the very end */

    left = (size_t) (ins - base);
    right = strlen(ins);

    for (unsigned long n = 2; n < 100000000UL; ++n) {
        char suffix[32];
        snprintf(suffix, sizeof suffix, " (%lu)", n);
        size_t slen = strlen(suffix);
        if (left + slen + right + 1 > namesz) {
            /* not enough room: shrink the stem so the suffix always fits */
            if (slen + right + 1 >= namesz)
                left = 0;
            else
                left = namesz - slen - right - 1;
        }
        snprintf(name, namesz, "%.*s%s%.*s", (int) left, base, suffix,
                 (int) right, ins);
        if (!used_find(name)) {
            used_add(name);
            return;
        }
    }
}

/* Ensure we actually have a handle for the packfile, exit if not.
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

/*
 * PNG validation machinery (unchanged from lununpack_png.c; the .png entries
 * are validated instead of just dumped so bad decryptions are visible).
 */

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
        total = (size_t)((uint64_t)h * (1 + (((uint64_t)w * bits_per_pixel + 7) / 8)));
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
    uint32_t w = 0, h = 0;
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
        if (off + 12 + (uint64_t)clen > len)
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
        zs.avail_in = (uInt) idat_have;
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

done:
    free(raw);
    free(idat);
    if (ok) {
        *out_w = w;
        *out_h = h;
        *out_depth = depth;
        *out_ctype = ctype;
        *out_interlace = interlace;
    }
    return ok;
#undef SET_ERR
}

/*******************************************************************************
 * All-file extraction (like the original lunpack.c).
 ******************************************************************************/


/* Seeks to and verifies the 8-byte LZSS header of a blob, then reads and
 * Blowfish-decrypts the payload. *plain_out receives malloc'd plaintext of
 * *plain_len bytes. The LZSS header is skipped and the plaintext truncated
 * to the declared size, like the game's LunaLzss.cpp loader. Entries that
 * already have no LZSS header (<8 bytes or bad magic) are copied as-is and
 * flagged with *flagged_weird = 1. Returns 0 on success, -1 on hard error. */
static int extract_blob(const packitem *p,
                        unsigned char **plain_out, size_t *plain_len,
                        int *flagged_weird) {
    unsigned char hdr[8];
    uint32_t declared;
    size_t payload_len, blocks_len, got, skip_check_len;
    unsigned char *buf;

    *plain_out = NULL;
    *plain_len = 0;
    *flagged_weird = 0;

    if (p->length < 8) { /* nothing meaningful; write degenerate file as-is */
        printf("  - length %u below LZSS header size; extracting raw\n", p->length);
        buf = (unsigned char *) malloc(p->length + 1);
        if (buf == NULL)
            return -1;
        fseek(packfile, p->start, SEEK_SET);
        got = fread(buf, 1, p->length, packfile);
        *plain_out = buf;
        *plain_len = got;
        *flagged_weird = 1;
        return 0;
    }

    fseek(packfile, p->start, SEEK_SET);
    fread(hdr, 1, 8, packfile);

    if (hdr[0] != 'L' || hdr[1] != 'Z' || hdr[2] != 'S' || hdr[3] != 'S') {
        printf("  - WARNING: blob magic is not 'LZSS' (%02x %02x %02x %02x); extracting raw\n",
               hdr[0], hdr[1], hdr[2], hdr[3]);
        buf = (unsigned char *) malloc(p->length + 1);
        if (buf == NULL)
            return -1;
        fseek(packfile, p->start, SEEK_SET); /* the header probe moved the cursor */
        got = fread(buf, 1, p->length, packfile);
        *plain_out = buf;
        *plain_len = got;
        *flagged_weird = 1;
        return 0;
    }

    declared = rd32le(hdr + 4);
    payload_len = p->length - 8;

    if (declared > payload_len) {
        printf("  - WARNING: declared size %u exceeds payload %d; extracting payload as-is\n",
               (unsigned)declared, (int)payload_len);
        skip_check_len = payload_len;
        declared = (uint32_t)payload_len;
    } else {
        skip_check_len = declared;
    }

    /* round the declared size up to block size for the decrypt step, like
     * the game's FUN_00466fb0 allocator does (padding is cut off later) */
    blocks_len = ((size_t)declared + 7) / 8 * 8;
    if (blocks_len > payload_len) {
        blocks_len = payload_len - payload_len % 8; /* decrypt whole blocks only */
    }

    buf = (unsigned char *) malloc(blocks_len + 1);
    if (buf == NULL)
        return -1;
    got = fread(buf, 1, blocks_len, packfile);
    if (got != blocks_len)
        printf("  - WARNING: expected %d payload bytes, read %d\n",
               (int)blocks_len, (int)got);

    decrypt_blowfish_ecb(buf, blocks_len);

    *plain_out = buf;
    *plain_len = skip_check_len;

    if (declared != payload_len && skip_check_len > blocks_len) {
        printf("  - WARNING: declared size %u exceeds decrypted block area %d\n",
               (unsigned)declared, (int)blocks_len);
        *plain_len = blocks_len;
    }

    return 0;
}

/* Parses packfile and writes out each file within it.
 * Preserves directory structure.
 */
int unpack_file() {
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
            printf("ERROR: could not read entry %u; index truncated?\n", i);
            exit(EXIT_FAILURE);
        }
        files[i] = p;
    }

    // write out each file
    for (i = 0; i < itemcount; ++i) {
        char outputname[PATH_BUF];
        char rawname[65];
        char pname[PATH_BUF];
        unsigned char *plain;
        size_t plain_len;
        int weird;

        stat_total++;

        printf("[%4d] %08x .. %s\n", i + 1, files[i].start, files[i].name);

        /* copy the name out safely (not NUL-terminated in 64 bytes) */
        memcpy(rawname, files[i].name, 64);
        rawname[64] = '\0';
        if (rawname[0] == '\0') {
            printf("  - WARNING: entry %u has empty name; skipped\n", i);
            continue;
        }

        if (extract_blob(&files[i], &plain, &plain_len, &weird) != 0) {
            printf("  - ERROR: extraction failed; skipped\n");
            continue;
        }
        stat_weird += weird;

        /* repair the name: Shift-JIS -> UTF-8, illegal characters, etc. */
        if (sanitize_path_name(pname, sizeof pname, rawname)) {
            stat_names_fixed++;
            printf("  - name repaired: %s\n", pname);
        }

        if (name_is_png(pname)) {
            /* validate PNG entries so a bad decryption can't sneak out quietly */
            uint32_t w, h;
            int depth, ctype, interlace;
            char err[256];
            if (validate_png(plain, plain_len, &w, &h, &depth, &ctype,
                             &interlace, err, sizeof(err))) {
                stat_png_valid++;
                printf("  - PNG OK: %ux%u, %d-bit color type %d\n",
                       w, h, depth, ctype);
            } else {
                stat_png_invalid++;
                printf("  - PNG VALIDATION FAILED: %s -- wrote anyway, review!\n",
                       err);
            }
        }

        substitute_chars(pname, '\\', '/'); // packfile uses \ for its path separator, change to /
        if (pname[0] == '\0') { /* name was entirely illegal; rename */
            snprintf(pname, sizeof pname, "unnamed_%04u", i);
            stat_names_fixed++;
        }
        make_unique_name(pname, sizeof pname);

        int need = snprintf(outputname, sizeof outputname, "%s/%s", outputfolder, pname);
        if (need < 0 || (size_t) need >= sizeof outputname) {
            printf("  - WARNING: output path too long; skipped\n");
            free(plain);
            continue;
        }

        prepare_directory_tree(outputname);

        printf("  - Writing %d bytes to %s...\n", (int)plain_len, outputname);

        outputfile = fopen(outputname, "wb");
        if (outputfile == NULL) {
            perror("  - ERROR: ");
        } else {
            if (fwrite(plain, 1, plain_len, outputfile) != plain_len)
                printf("  - ERROR: short write to %s\n", outputname);
            fclose(outputfile);
            stat_written++;
            stat_bytes += (unsigned long long) plain_len;
        }

        free(plain);
    }

    printf("\n==== Summary ====\n");
    printf("Entries in index : %u\n", stat_total);
    printf("Files written    : %u\n", stat_written);
    printf("Bytes extracted  : %llu\n", stat_bytes);
    printf("PNGs valid       : %u\n", stat_png_valid);
    printf("PNGs INVALID     : %u\n", stat_png_invalid);
    printf("Odd/raw blobs    : %u\n", stat_weird);
    printf("Names repaired   : %u\n", stat_names_fixed);
    printf("Name collisions  : %u\n", stat_name_dupes);
    printf("Folder           : %s\n", outputfolder);

    return 0;
}

/* Main, of course. Checks arguments, sets up paths and handles, etc.
 */
int main(int argc, char *argv[]) {
    if (argc > 3) {
        printf("lunpack_all: Unpacks all files from an encrypted Luna/AIMS packfile. \n");
        printf("Usage: lunpack_all [packfile [keyfile]] \n\n");
        printf("defaults: packfile = lcps.p, keyfile = thmj3g.key (56 bytes)\n");
        printf("Each blob is decrypted with Blowfish, its 8-byte LZSS header\n");
        printf("removed and the plaintext cut to the declared size, then all\n");
        printf("files are written into a folder named after the packfile.\n");
        printf(".png entries are also structurally validated.\n");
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
    if (strcmp(strtok(NULL, "."), "mus") == 0) { // check text after first .
        printf(".mus file detected, appending -music to folder name.\n");
        strcat(outputfolder, "-music");
    }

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
    printf("Blowfish initialized with 56-byte key from %s.\n\n", keyname);

    if (errno == EACCES) {
        printf("ERROR: Could not create output folder %s.\n", outputfolder);
        return EXIT_FAILURE;
    }

    printf("Extracting ALL files from %s into %s/\n\n", packname, outputfolder);
    unpack_file();
    fclose(packfile);

    return EXIT_SUCCESS;
}
