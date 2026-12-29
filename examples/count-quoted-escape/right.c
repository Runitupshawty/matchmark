int example(const char *text) {
    int inside = 0, count = 0;
    for (int i = 0; i < 5; i++) {
        char c = text[i];
        if (!inside) {
            if (c == '"')
                inside = 1;
        } else if (c == '"') {
            inside = 0;
        } else if (inside == 2) {
            inside = 1;
            count++;
        } else if (c == '\\') {
            inside = 2;
        } else {
            count++;
        }
    }
    return count;
}
