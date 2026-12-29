unsigned example(unsigned *buffer, unsigned i, unsigned j, unsigned x) {
    unsigned before = buffer[j];
    buffer[i] = x;
    return i == j ? x : before;
}
