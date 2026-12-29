int example(const unsigned char *header) {
    return header[0] == 0x7f && header[1] == 'E' && header[2] == 'L' && header[3] == 'F';
}
