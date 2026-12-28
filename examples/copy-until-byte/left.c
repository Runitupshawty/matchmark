void *example(unsigned char *to, const unsigned char *from, int last, unsigned count) {
    for (; count; count--)
        if ((*to++ = *from++) == (unsigned char)last)
            return to;
    return 0;
}
