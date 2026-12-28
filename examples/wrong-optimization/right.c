unsigned example(int x, unsigned low, unsigned high) {
    unsigned bounded = x < 0 ? low : (unsigned)x;
    return x > 65535 ? high : bounded;
}
