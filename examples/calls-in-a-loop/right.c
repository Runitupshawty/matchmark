int ready(int line);

int tries(int line) {
    int n = 0;
    while (n < 10 && !ready(line))
        n++;
    return n;
}
