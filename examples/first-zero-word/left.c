unsigned example(const unsigned *words) {
    unsigned i = 0;
    while (i < 10 && words[i])
        i++;
    return i;
}
