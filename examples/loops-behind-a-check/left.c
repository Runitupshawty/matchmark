unsigned example(const unsigned *words, unsigned count) {
    unsigned total = 0;
    for (unsigned i = 0; i < count; i++) total += words[i];
    return total;
}
