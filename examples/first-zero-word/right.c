unsigned example(const unsigned *words) {
    for (unsigned i = 0; i < 10; i++)
        if (words[i] == 0)
            return i;
    return 10;
}
