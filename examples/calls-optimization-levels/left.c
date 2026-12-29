int g(int);
int h(int, int);

int f(int x, int y) {
    int sum = g(x + y);
    int difference = g(x - y);
    return h(sum, difference) + 2 * x;
}
