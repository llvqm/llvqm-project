#include "Parity.h"

bool parity(unsigned n) {
    unsigned k = n;
    bool odd = false;
    while (k != 0) {
        k = k - 1;
        odd = !odd;
    }
    return odd;
}
