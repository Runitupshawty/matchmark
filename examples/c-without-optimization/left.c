unsigned example(unsigned x) {
    unsigned reversed = 0;
    for (int i = 0; i < 8; i++) {
        reversed = reversed << 1 | (x & 1);
        x >>= 1;
    }
    return reversed;
}
