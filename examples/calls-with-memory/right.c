void limit(int *change, const int *account);

int f(int *account, int amount) {
    int change = 2 * amount + account[1];
    limit(&change, account);
    account[0] += change;
    return change;
}
