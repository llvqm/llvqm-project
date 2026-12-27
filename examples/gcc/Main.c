#include "Parity.h"
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2 || argv[1][0] < '0' || argv[1][0] > '9' || argv[1][1])
        return 2;
    bool result = parity(argv[1][0] - '0');
    printf("%d\n", result);
    return 0;
}
