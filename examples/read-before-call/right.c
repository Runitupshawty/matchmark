void g(void);

int f(int *p) {
    int v = *p;
    g();
    return v;
}
