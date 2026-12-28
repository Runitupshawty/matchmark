void example(unsigned *restrict to, const unsigned *restrict from) {
    for (int i = 0; i < 4; i++)
        to[i] = from[3 - i];
}
