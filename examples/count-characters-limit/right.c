int example(const unsigned char *text) {
    int count = 0, i = 0;
    while (i < 6) {
        unsigned char c = text[i];
        if (c < 0x80)
            i += 1;
        else if (c <= 0xe0)
            i += 2;
        else
            i += 3;
        count++;
    }
    return count;
}
