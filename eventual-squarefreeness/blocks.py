"""Matrix support versus contacts. Uses the companion module pencil.py."""
from pencil import labels, columns, matrix, fmpz_mat, comb, monotonic
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

# These are positive controls in finite characteristic, not complex examples.
cases = [(5, 53, 34, [36, 30, 1], 2), (11, 31, 0, [26, 0, 0, 1], 4),
         (12, 113, 0, [26, 79, 1], 3), (36, 43, 0, [28, 0, 0, 15, 0, 0, 1], 6)]


def row(n, a, u):
    f, g, h = 0*a, a**0, a
    for j in range(1, n):
        f, g, h = g, h, a*h + j*u*g + j*(j-1)*f
    return comb(n, 2)*f, g, h


def right(n, a, u):
    q = [0*a for _ in range(n+2)]
    for d in reversed(range(n+1)):
        rhs = int(d == n) + u*q[d-1] - a*q[d] - (d+1)*q[d+1]
        if d >= 2:
            q[d-2] = rhs
        else:
            assert rhs == 0
    return [q[i]*q[j] - q[i-1]*q[j+1] for i, j in labels(n)]


def left(n, a, u):
    seq = [(a**0, 0*a), (0*a, a**0)]
    for j in range(n-1):
        seq.append(tuple(u*seq[j+1][l] - a*seq[j][l] - j*seq[j-1][l]
                         for l in range(2)))
    assert all(w == 0 for w in seq[n])
    def det(x, y):
        return x[0]*y[1] - x[1]*y[0]
    return [det(seq[i], seq[j+1]) for i, j in labels(n)]


def dot(f, g):
    return sum(a*b for a, b in zip(f, g))


def block(n, p, v, mod, count):
    K = fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(mod))
    X, u = fq_default_poly_ctx(K).gen(), K(v)
    _, prev, f = row(n, X, u)
    roots = [a for a, m in f.gcd(prev).roots() if m == 1]
    assert len(roots) == count == f.gcd(prev).degree()
    lab = labels(n)
    idx = {ij: l for l, ij in enumerate(lab)}
    base = list(columns(n, 0, 1))
    tilt = list(columns(n, 1, 1))
    def act(cols, z):
        t = [K(0) for _ in z]
        for c, w in zip(cols, z):
            for i, b in c:
                t[i] += b*w
        return t
    U = [left(n, a, u) for a in roots]
    J = [row(n, a, u)[0] for a in roots]
    slopes = []
    table = []
    for i, a in enumerate(roots):
        r = right(n, a, u)
        assert r[-1] == 1 and J[i] != 0
        h = act(base, r)
        assert h == [u*x for x in r]
        assert [dot(w, r) for w in U] == [J[i]*int(i == j) for j in range(count)]
        tilted = act(tilt, r)
        slopes.append(dot(U[i], tilted)/J[i] - u)
        assert 6*slopes[-1] == u*u-3*a
        shift = [r[idx[l-1, j-1]] if l else K(0) for l, j in lab]
        # Column i of the raw shift T, expressed in the monic wedge basis.
        t = [dot(w, shift)/scale for w, scale in zip(U, J)]
        assert 3*t[i] == a
        table.append([(a-b)**2*z for b, z in zip(roots, t)])
    for i, a in enumerate(roots):
        for j, b in enumerate(roots):
            if i == j:
                assert table[i][j] == 0
            else:
                assert table[i][j] == 2
                assert table[i][j] == (b-a)/(slopes[i]-slopes[j])
    level = sum(table[i][j]*table[j][i] for i in range(count) for j in range(count))
    assert level == K(4*count*(count-1))
    print('n p u K dim ordered trace', n, p, v, count, len(lab), count*(count-1), level)


def spatial(n):
    N = comb(n, 2)
    H = matrix(n, 0, 1)
    S = matrix(n, 0, 0)
    T = fmpz_mat(N, N)
    pos = {v: k for k, v in enumerate(labels(n))}
    for (i, j), l in pos.items():
        if j < n-2:
            T[pos[i+1, j+1], l] = 1
    X = T - (matrix(n, 1, 1)-H) - S*(S-H)
    assert X*H == H*X
    f, g, h = 0*X, H**0, X
    for j in range(1, n):
        f, g, h = g, h, X*h + j*H*g + j*(j-1)*f
    assert g == h == 0*X
    # Recover basis columns independently from the two U rows.
    U = [(H**0, 0*X), (0*X, H**0)]
    for j in range(n-1):
        U.append(tuple(H*U[j+1][l] - X*U[j][l] - j*U[j-1][l] for l in range(2)))
    for k, (i, j) in enumerate(labels(n)):
        col = U[i][0]*U[j+1][1] - U[i][1]*U[j+1][0]
        assert all(col[r, 0] == int(k == r) for r in range(N))
    return N


if __name__ == '__main__':
    limit = monotonic() + 90
    print('integer basis columns, n=2..14:', sum(spatial(n) for n in range(2, 15)))
    for case in cases:
        if monotonic() > limit:
            raise TimeoutError(case)
        block(*case)
