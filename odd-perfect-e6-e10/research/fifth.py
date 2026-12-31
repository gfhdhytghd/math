"""Exact F_5 certificate for the two substitutes in e6-five.md."""


def trim(v):
    v = list(v)
    while v and not v[-1]:
        v.pop()
    return tuple(v)


def add(*args):
    n = max(map(len, args), default=0)
    return trim(sum(v[i] for v in args if i < len(v)) % 5 for i in range(n))


def multiply(a, b):
    v = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] = (v[i + j] + x*y) % 5
    return trim(v)


def mod(a, b):
    if not b:
        raise ZeroDivisionError
    while len(a) >= len(b):
        c = (-a[-1] * pow(b[-1], -1, 5)) % 5
        a = add(a, (0,)*(len(a)-len(b)) + multiply((c,), b))
    return a


def coprime(a, b):
    while b:
        a, b = b, mod(a, b)
    return len(a) == 1


def power(a, n):
    v = (1,)
    for _ in range(n):
        v = multiply(v, a)
    return v


P = (
    "3412344 1310300 2143300 0120000 4210000 0000000",
    "4204243 1313430 3313100 0434000 3200000 1000000",
)


def check():
    if not __debug__:
        raise RuntimeError("run fifth.py without -O to enable the finite-field assertions")
    X = (0, 1)
    F = (1,)*7
    U = power(F, 4)
    L = trim(multiply((1, 1), U)[:15])
    C = trim(multiply((1, 1), power(U, 2))[:15])
    assert L == (1, 0, 4, 0, 0, 1, 0, 0, 0, 4, 1)
    assert C == (1, 4, 4, 1, 0, 2, 3, 0, 0, 3, 0, 2, 1, 4, 4)
    assert coprime(L, F) and coprime(C, F)
    assert sum(x*(-1)**i for i, x in enumerate(L)) % 5 == 1
    at_zero = []
    for poly in P:
        terms = []
        for i, row in enumerate(poly.split()):
            if not i:
                at_zero.append(tuple(map(int, row)))
            for j, a in enumerate(map(int, row)):
                if not a:
                    continue
                assert i+j <= 5 or (i+j == 6 and j >= 2)
                f = multiply(power(X, i+15*(6-j)), power(C, j))
                terms.append(multiply((a,), f))
        assert not mod(add(*terms), U)
    assert all(len(v) == 7 and v[-1] for v in at_zero)
    assert coprime(*at_zero)
    coeff = [trim(map(int, s)) for s in P[0].split()]
    assert not coeff[5] and coprime(coeff[3], coeff[4])
    # Distinctness of (1+z+z^2)/z^3 on the primitive seventh roots.
    for i in range(1, 7):
        for j in range(1, i):
            v = [0]*7
            for k in [1, 2, 3]:
                v[(-i*k) % 7] += 1
                v[(-j*k) % 7] -= 1
            assert coprime(trim(x % 5 for x in v), F)
    print("F5: 2 polynomial identities, coprime specialization and 15 distinct pairs OK")


if __name__ == "__main__":
    check()
