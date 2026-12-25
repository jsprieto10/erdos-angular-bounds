"""Integer/rational verification of Mellin certificates, Python 3.10+.

Input: A. Ledesma Márquez, Zenodo 25400557, angles.json (CC BY 4.0).
No optimizers or third-party packages. See PROOF.md for the definitions.
"""

import json
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path


# Each entry: g, fiber baseline T, correction S to the angular polynomial,
# three affine targets, tangent (None sets the coverage slope), and bound.
# T and the coefficients of S are in 1e-9 units. Targets use the source units.
TESTS = [
    (2, 999684590, [-580000, 21486, 3756175, -4933547, 5648721, 6030217, -11290757],
     [-7921328503288891392, -11955215751955470, 11458424641628916], None, 746782),
    (3, 1000000736, [42000, 521393, -2347020, 10310262, -20408496, 20496918, -8529529],
     [14568567660697206784, 1335265972926666, 6604854526787103], None, 992893),
    (2, 10**9, [-184000, -742231, 64179591, -359925457, 811722822, -791723178, 276539669],
     [-9378716456427843584, 166199400662474688, 193469821133528064], F(2901, 1000), 2897361),
]


def even_part(i, j):
    out = [0] * ((i+j)//2 + 1)
    for a in range(i+1):
        for b in range(a % 2, j+1, 2):
            out[(a+b)//2] += (-1)**b * comb(i, a) * comb(j, b)
    return out


EVEN = {(i, j): even_part(i, j) for i in range(13) for j in range(13)}


def rows(data, need_kernel=True):
    grid = [[0]*7 for _ in range(7)]
    diag = [0]*13
    for row in data:
        assert all(i >= 0 and j >= 0 and i+j <= 12 for i, j, _ in row)
        for i, j, a in row:
            for k, l, b in row:
                q = factorial(i+j+k+l)*a*b
                for r, v in enumerate(EVEN[i+j, k+l]):
                    diag[r] += q*v
                if need_kernel:
                    for r, v in enumerate(EVEN[i, l]):
                        for s, w in enumerate(EVEN[j, k]):
                            grid[r][s] += q*v*w
    return grid, diag


def add_square(matrix, p):
    for i, a in enumerate(p):
        for j, b in enumerate(p):
            matrix[i][j] += a*b


def transpose(matrix):
    return list(zip(*matrix))


def bern(v):
    # Power basis on [0,1] to Bernstein ordinates, scaled by degree factorial.
    n = len(v)-1
    return [sum(v[i]*comb(j, i)*factorial(i)*factorial(n-i) for i in range(j+1))
            for j in range(n+1)]


def halve(v):
    # de Casteljau subdivision: both halves carry a common factor 2**degree.
    left, right = [], []
    while v:
        shift = len(v)-1
        left.append(v[0] << shift)
        right.append(v[-1] << shift)
        v = [a+b for a, b in zip(v, v[1:])]
    return left, right[::-1]


def positive(v, depth=0):
    if min(v) > 0:
        return 1
    if depth >= 48 or min(v[0], v[-1]) <= 0:
        raise ArithmeticError(('Nonpositive or unresolved interval', depth))
    return sum(positive(w, depth+1) for w in halve(v))


def rectangles(grid, depth=0):
    if all(min(row)>0 for row in grid):
        return 1
    if depth >= 36 or min(row[j] for row in (grid[0], grid[-1]) for j in (0, -1)) <= 0:
        raise ArithmeticError(('Nonpositive or unresolved rectangle', depth))
    # Split the second variable and exchange coordinates, so axes alternate.
    a, b = zip(*(halve(row) for row in grid))
    return rectangles(transpose(a), depth+1) + rectangles(transpose(b), depth+1)


def square_test(grid):
    assert grid == [list(v) for v in transpose(grid)]
    return rectangles([bern(row) for row in transpose([bern(row) for row in grid])])


def symbol(poly):
    # Write poly(z) as a polynomial in 1-z; multiply out its Fourier symbol.
    n = len(poly)
    result = [F(0)]*n
    basis = [1]
    for j in range(n):
        c = (-1)**j * sum(poly[i]*comb(i, j) for i in range(j, n))
        for i, x in enumerate(basis):
            result[i] += F(c*x, factorial(2*j))
        basis = [(2*j+1)**2*x+y for x, y in zip(basis+[0], [0]+basis)]
    return result


def build(data):
    k, d = rows(data['high'])
    k0, _ = rows(data['low'])
    for p in data['product']:
        add_square(k, p)
    for p, _ in data['affine']:
        add_square(k0, p)
    k0[0][0] += data['a']**2
    residual = [[v-w for v, w in zip(r, s)] for r, s in zip(k, k0)]
    cells = square_test(residual)
    diagonal = [0]*13
    for i, row in enumerate(k):
        for j, val in enumerate(row):
            diagonal[i+j] += val
    # Reconstruct the source's h. The old diag rows only define a polynomial.
    _, z = rows(data['diag'], False)
    omega = sum(sum(x*factorial(2*(i+j))//(2**(i+j)*factorial(i+j))
                    for i, j, x in row)**2 for row in data['diag'])
    h = [u-v-2*w for u, v, w in zip(d, z, diagonal)]
    h[0] += omega + 2*data['a']*data['b'] - 2*data['g']*data['scale']
    for p, t in data['affine']:
        for i, x in enumerate(p):
            h[i] += 2*t*x
    print('g =', data['g'], 'strict residual rectangles:', cells)
    return k, diagonal, d, h


def check(data, tables, settings):
    g, t, s, targets, tau, bound = settings
    assert g == data['g'] and len(targets) == len(data['affine']) == 3
    k, diagonal, d, h = tables
    c = data['scale']
    unit = 10**9
    assert c>0 and t>0 and data['a']>0
    e = [x*unit for x in h]
    for i, x in enumerate(s):
        e[i] -= x*c
    lower = e[:]
    if tau is not None:
        lower[0] += 2*(g-1)*t*c
    intervals = positive(bern(lower))
    slack = [[0]*13 for _ in range(13)]
    for i, y in enumerate(e):
        slack[i][0] += y
        slack[0][i] += y
    slack[0][0] += 4*(g-1)*t*c
    for i, row in enumerate(k):
        for j, y in enumerate(row):
            slack[i][j] -= 4*(g-1)*unit*y
    count = square_test(slack)
    J = [(x-2*y)*unit-z for x, y, z in zip(d, diagonal, e)]
    J[0] += 2*t*c
    for target, (p, _) in zip(targets, data['affine']):
        for i, v in enumerate(p):
            J[i] += 2*unit*target*v
    m = [x/(unit*c) for x in symbol(J)]
    alpha = F(data['a']**2, c)
    price = F(sum(x*x for x in targets), c)
    T = F(t, unit)
    coverage = tau is None
    if coverage:
        tau = ((2*g+2)*T-m[0])/(2*alpha)
    assert tau > 0
    # Test m(y)-m(0)+alpha*tau at y >= 0 via y = u/(1-u).
    # In the degree 12 Bernstein basis, divide power coefficients by C(12,i).
    coeff = [alpha*tau]+m[1:]
    den = 1
    for x in coeff:
        den *= x.denominator
    b = [int(x*den)*factorial(i)*factorial(12-i) for i, x in enumerate(coeff)]
    pieces = positive(b)
    linear = m[0]+2*alpha*tau
    constant = price + alpha*tau**2
    if coverage:
        assert linear == (2*g+2)*T
        ratio = constant/(4*g*T)
        name = 'coverage'
    else:
        assert linear > 2*g*T
        ratio = constant/(linear-2*g*T)
        name = 'log mean'
    assert 0 < ratio < F(bound, 10**6), (name, ratio*10**9//1)
    print(name, 'g =', g, 'poly intervals / square boxes / spectral intervals:',
          intervals, count, pieces, '; bound in billionths (rounded up):',
          -((-ratio*10**9)//1))


def finite_check():
    # Regression only: integrate a signed cubic row in two ways at five shifts.
    def coefficients(x, y):
        return (1, 2*x-3*y, 2*x*y, 5*x*x*y)

    def integral(v, w, s):
        return sum(x*y*factorial(i+j)/s**(i+j+1)
                   for i, x in enumerate(v) for j, y in enumerate(w))

    count = 0
    for mask in range(1, 1 << 6):
        points = [x for x in range(1, 7) if mask >> (x-1) & 1]
        diff, sums = {}, {}
        for x in points:
            for y in points:
                diff.setdefault(x-y, []).append((x, y))
                sums.setdefault(x+y, []).append((x, y))
        for h in range(-2, 3):
            lhs = sum(integral(coefficients(x, y), coefficients(u, v), F(x+y+u+v, 2))
                      for d in diff for x, y in diff[d] for u, v in diff.get(d+h, []))
            rhs = sum(integral(coefficients(x, y), coefficients(u, v), F(2*s+h, 2))
                      for s in sums for x, v in sums[s] for u, y in sums.get(s+h, []))
            assert lhs == rhs
            count += 1
    print('Shifted crossing examples:', count)


def main():
    if not __debug__:
        raise RuntimeError('Do not disable assertions.')
    data = json.loads(Path(__file__).with_name('angles.json').read_text(encoding='utf-8'))
    assert [d['g'] for d in data] == [2, 3]
    for d in data:
        tables = build(d)
        for settings in TESTS:
            if settings[0] == d['g']:
                check(d, tables, settings)
    # Machin formula; two alternating partial sums give a rational lower bound.
    pi_lo = 16*sum(F((-1)**j, (2*j+1)*5**(2*j+1)) for j in range(8))
    pi_lo -= 4*sum(F((-1)**j, (2*j+1)*239**(2*j+1)) for j in range(3))
    assert 4*F(2897361, 10**6) < pi_lo*F(1920686, 10**6)**2
    print('Growth comparison passed: 1.920686')
    finite_check()


if __name__ == '__main__':
    main()
