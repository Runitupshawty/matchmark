/* CRC-32 of length bytes, one byte at a time with a table of 256 words. */
unsigned example(const unsigned char *data, unsigned length, const unsigned *table) {
    unsigned crc = 0xffffffff;
    for (unsigned i = 0; i < length; i++)
        crc = crc >> 8 ^ table[(crc ^ data[i]) & 255];
    return ~crc;
}
