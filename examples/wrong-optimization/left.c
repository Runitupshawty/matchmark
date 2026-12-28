unsigned example(int x, unsigned low, unsigned high) {
    unsigned other = x < 0 ? low : high;
    return (unsigned)x < 65536 ? other : (unsigned)x;
}
