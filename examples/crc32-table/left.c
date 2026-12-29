/* CRC-32 of length bytes, one bit at a time. The table is not used. */
unsigned example(const unsigned char *data, unsigned length, const unsigned *table) {
    unsigned crc = 0xffffffff;
    for (unsigned i = 0; i < length; i++) {
        crc ^= data[i];
        for (int bit = 0; bit < 8; bit++)
            crc = crc >> 1 ^ (0xedb88320 & -(crc & 1));
    }
    return ~crc;
}
