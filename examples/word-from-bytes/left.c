unsigned example(const unsigned char *from) {
    return from[0] | from[1] << 8 | from[2] << 16 | (unsigned)from[3] << 24;
}
