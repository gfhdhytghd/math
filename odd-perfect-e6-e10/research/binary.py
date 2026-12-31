"""Small polynomial checks for the residue-characteristic two arguments.

The i-th bit is the coefficient of t^i. All operations use GF(2)[t].
No sampling at a finite list of residue classes is used.
"""

from functools import reduce
from operator import xor


def mul(*factors):
    value = 1
    for right in factors:
        temp = 0
        while right:
            bit = right & -right
            temp ^= value << (bit.bit_length() - 1)
            right ^= bit
        value = temp
    return value


def power(x, n):
    return mul(*([x] * n))


def diff(x):
    return sum(1 << (i-1) for i in range(1, x.bit_length(), 2) if x >> i & 1)


def divide(x, y):
    if not y:
        raise ZeroDivisionError
    q = 0
    while x.bit_length() >= y.bit_length():
        k = x.bit_length() - y.bit_length()
        x ^= y << k
        q |= 1 << k
    return q, x


def gcd(x, y):
    while y:
        x, y = y, divide(x, y)[1]
    return x


def geom(x, n):
    return reduce(xor, (power(x, i) for i in range(n)))


def same(a, b):
    if a != b:
        raise ArithmeticError(("binary polynomial mismatch", a, b))


def check_qq():
    t = 2
    f5 = geom(t, 5)
    same(gcd(f5, diff(f5)), 1)
    same(f5, 1 ^ mul(t, power(t ^ 1, 3)))
    same(diff(f5), power(t ^ 1, 2))

    # Large Z and nonconstant L. Check Aq=f(p) for the claimed q+1.
    p = mul(t, power(t ^ 1, 2))
    q = 1 ^ mul(power(t, 3), t ^ 1)
    same(mul(geom(t, 3), q), geom(p, 3))

    g = power(power(t ^ 1, 3) ^ 1, 3) ^ t
    same(diff(g), power(power(t, 4) ^ t ^ 1, 2))
    same(gcd(g, diff(g)), 1)

    # In the quotient by F5(t), c = t^3. Both numerators vanish.
    c = power(t, 3)
    same(divide(t ^ power(c, 2), f5)[1], 0)
    same(1 ^ mul(t ^ 1, t ^ c), f5)

    # Alternate elimination using the short quotient modulo J.
    # The degree in t is < 16 before c is encoded by t^16, so this
    # coefficient comparison also checks the bivariate identity.
    c = 1 << 16
    same(f5 ^ mul(power(t ^ 1, 2), t ^ power(c, 2)),
         power(1 ^ mul(t ^ 1, t ^ c), 2))

    # e10-qq (10) after eliminating B' and p' by pJ = F5(Z).
    # Every exponent of Z, J, dZ, dJ is below 8.
    Z, J, dZ, dJ = (1 << 8**i for i in range(4))
    dBJJ = mul(power(Z ^ 1, 2), dZ, J) ^ mul(geom(Z, 5), dJ)
    same(mul(dZ, J) ^ mul(Z ^ 1, dJ) ^ dBJJ,
         mul(Z, Z, mul(J, dZ) ^ mul(geom(Z, 3), dJ)))

    # Substitute Z = C^2 + JL into the second expression for dC.
    C, J, L, dJ, dL = (1 << 8**i for i in range(5))
    Z = power(C, 2) ^ mul(J, L)
    dZ = mul(dJ, L) ^ mul(J, dL)
    same(mul(J, dZ) ^ mul(geom(Z, 3), dJ),
         mul(J, J, dL) ^ mul(power(Z ^ C ^ 1, 2), dJ))


def check_large_q():
    # Use powers of one indeterminate to separate coefficients. Each
    # variable has degree < 8 in the identities below.
    Z, P, L = (1 << (8**i) for i in range(3))
    f = lambda t: geom(t, 3)
    same(mul(1 ^ Z, geom(Z, 5)), 1 ^ power(Z, 5))
    # From Z^2 L = p + 1 + (1+Z)J, after multiplication by p
    # and substitution of pJ = F5(Z).
    same(mul(P, P ^ 1) ^ mul(1 ^ Z, geom(Z, 5)),
         f(P) ^ power(Z, 5))
    # Check both identities of e10-binary (4) with Z, p, L, V, D
    # independent. The exponents in each variable are < 6,3,2,3,3
    # respectively, so substitution by these powers is injective.
    Z, P, L, V, D = (1 << i for i in (1, 6, 18, 36, 108))
    K = mul(P, L) ^ power(Z, 3)
    U = mul(P, V) ^ mul(Z, Z, D)
    Zprime = D ^ mul(L, U)
    same(mul(K, V) ^ D, Zprime ^ mul(Z, Z, mul(L, D) ^ mul(Z, V)))
    # The difference without assuming f(p) = Z² K is (f(p) + Z² K) V².
    lhs = power(U, 2) ^ mul(U, V) ^ power(V, 2)
    rhs = mul(Z, Z, Zprime, V) ^ mul(power(Z, 4),
          power(D, 2) ^ mul(mul(L, D) ^ mul(Z, V), V))
    same(lhs ^ rhs, mul(f(P) ^ mul(Z, Z, K), V, V))


def check_caps():
    t = 2
    X = t ^ 1
    f5 = geom(t, 5)
    Z = power(X, 3)
    U = power(X, 4) ^ power(X, 3) ^ power(X, 2) ^ 1
    same(f5, 1 ^ mul(t, Z))
    same(U, mul(t, power(t, 3) ^ power(t, 2) ^ 1))
    same(geom(Z, 5), mul(f5, 1 ^ mul(Z, X, U)))
    same(diff(U), power(X, 2))
    same(gcd(U, diff(U)), 1)
    same(divide(U, Z)[1], 1 ^ power(X, 2))
    L = 1 << 16
    same(divide(power(U, 2) ^ mul(U, L) ^ power(L, 2)
                ^ geom(L, 3) ^ mul(power(X, 2), L), Z)[1], 0)

    # The descent replaces C by Y+1 before differentiating.
    same(geom(t ^ 1, 5), 1 ^ power(t, 3) ^ power(t, 4))

    # Z = C^2 + JL. Encoding the three variables as t, t^8, t^64
    # compares all coefficients, whose separate degrees are below 8.
    C, J, L = (1 << (8**i) for i in range(3))
    Z = power(C, 2) ^ mul(J, L)
    same(mul(C, Z, Z) ^ 1 ^ mul(Z ^ 1, J),
         mul(C ^ 1, geom(C, 5) ^ mul(C ^ 1, J))
         ^ mul(J, J, mul(C, L, L) ^ L))


if __name__ == '__main__':
    check_qq()
    check_large_q()
    check_caps()
    print("Binary polynomial checks passed")
