unsigned example(const unsigned *words) {
    unsigned sum = 0;
    for (int i = 0; i < 10; i++)
        sum += words[i];
    return sum;
}
