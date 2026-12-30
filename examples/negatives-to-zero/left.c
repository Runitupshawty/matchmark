void example(int *words, unsigned count) {
    for (unsigned i = 0; i < count; i++)
        if (words[i] < 0) words[i] = 0;
}
