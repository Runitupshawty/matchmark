int example(const signed char *from) {
    int largest = from[0];
    for (int i = 1; i < 5; i++)
        if (from[i] > largest)
            largest = from[i];
    return largest;
}
