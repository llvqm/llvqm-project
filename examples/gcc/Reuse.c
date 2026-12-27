#include "Parity.h"
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2 || argv[1][0] < '0' || argv[1][0] > '9' || argv[1][1])
        return 2;
    printf("%d\n", parity(argv[1][0] - '0'));
    return 0;
}
