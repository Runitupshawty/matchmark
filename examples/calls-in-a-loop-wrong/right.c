int ready(int line);

int tries(int line) {
    int n = 0;
    while (n < 9 && !ready(line))
        n++;
    return n;
}
