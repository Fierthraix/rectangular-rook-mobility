#!/usr/bin/env python3
"""Exact checks for rectangular rook mobility. No external packages or network."""
from itertools import product, permutations
from collections import Counter
from math import comb

# Calls below assume 1 <= m <= n. A bit in position i of column j marks (i,j).
def formula(m, n):
    if m == 1:
        return max(n - 1, 2*n - 4)
    if m == 2:
        return {2: 4, 3: 7}.get(n, 4*n - 6)
    if m == 3:
        return 6*n - 6
    if m == 4:
        return 9*n - 8
    if m == 5:
        return 12*n - 12
    if m == 6:
        return {6: 76, 7: 91}.get(n, 16*n - 22)
    return 4*(m - 2)*(n - 2) + 8


def words(m, n):
    # One digit per boundary distance, with the last digit continued.
    if m == 1:
        return str(min(4, n + 1)), '2'
    if m == 2:
        return {2: ('2','4'), 3: ('4','3')}.get(n, ('4','34'))
    if m == 3:
        return '4', '4' if n == 3 else '456'
    if m == 4:
        return '34', '567'
    if m == 5:
        return '466', '466' if n == 5 else '4678'
    if m == 6:
        return {6: ('356','578'), 7: ('468','4677')}.get(n, ('468','4678'))
    return '468', '468'


def profile(word, length):
    return [int(word[min(i, length-1-i, len(word)-1)]) for i in range(length)]


def charge(t, x, length):
    return max(0, t-2*x) + max(0, t-2*(length-1-x))


def certificate(m, n):
    row, col = words(m, n)
    r, c = profile(row, m), profile(col, n)
    assert max(r) <= 2*n and max(c) <= 2*m
    for i, j in product(range(m), range(n)):
        h = charge(r[i], j, n)
        v = charge(c[j], i, m)
        assert h + v <= 8, (m, n, i, j, h, v)
    return sum(r) + sum(c)


def witness(m, n):
    if m == 1:
        return [1] + [0]*(n-1) if n < 3 else [1] + [0]*(n-2) + [1]
    if m == 2:
        if n <= 3:
            return [1, 2, 1][:n]
        return [1, 2] + [0]*(n-4) + [2, 1]
    if m == 3:
        if n == 3:
            return [5, 2, 5]
        return [5, 2] + [0]*(n-4) + [2, 5]
    if m == 4:
        if n <= 5:
            return [9] + [2, 4, 2][:n-2] + [9]
        return [9, 2, 4] + [2]*(n-6) + [4, 2, 9]
    if m == 5:
        if n == 5:
            return [18, 9, 4, 18, 9]
        return [18, 9, 4] + [17]*(n-6) + [4, 18, 9]
    if m == 6:
        if n == 6:
            return [34, 17, 8, 4, 34, 17]
        if n == 7:
            return [34, 17, 4, 8, 4, 34, 17]
        return [34, 17, 4, 8] + [33]*(n-8) + [4, 8, 34, 17]
    ends = (1 << (m-1)) - 2
    return [ends] + [(1 << (m-1)) + 1]*(n-2) + [ends]


def line_loss(line):
    # A loss of four per rook is assigned to the vertical lines.
    k = len(line)
    left = next((i for i, b in enumerate(line) if b), k)
    right = next((i for i, b in enumerate(reversed(line)) if b), k)
    return left + right


def losses(m, columns):
    vertical = 0
    for x in columns:
        line = [(x >> i) & 1 for i in range(m)]
        vertical += 4*sum(line) + line_loss(line)
    horizontal = sum(line_loss([(x >> i) & 1 for x in columns]) for i in range(m))
    return horizontal, vertical


def moves(m, columns):
    # Independent ray tracing from each occupied source, stopping at a blocker.
    n = len(columns)
    answer = 0
    for j, mask in enumerate(columns):
        while mask:
            bit = mask & -mask
            mask -= bit
            i = bit.bit_length() - 1
            for di, dj in ((1,0),(-1,0),(0,1),(0,-1)):
                x, y = i + di, j + dj
                while 0 <= x < m and 0 <= y < n and not (columns[y] >> x) & 1:
                    answer += 1
                    x += di
                    y += dj
    return answer


def exhaustive(m, n):
    best = -1
    count = 0
    for columns in product(range(1 << m), repeat=n):
        value = moves(m, columns)
        assert value == 4*m*n - sum(losses(m, columns)), (m, n, columns)
        if best < value:
            best, count = value, 1
        elif best == value:
            count += 1
    assert best == formula(m, n)
    return best, count


def reduced_tables():
    # For a given pair of distances, take the shortest allowed line.
    # Entries beyond the final digit only decrease the total charge.
    for m, n in ((1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(3,3),(3,4),
                 (4,4),(5,5),(5,6),(6,6),(6,7),(6,8),(7,7)):
        r, c = words(m,n)
        matrix = []
        for i, ri in enumerate(map(int, r)):
            values = []
            for j, cj in enumerate(map(int, c)):
                length = max(n, 2*j+1)
                assert words(m,length) == (r,c)
                x = charge(ri,j,length) + charge(cj,i,m)
                assert x <= 8
                values.append(str(x))
            matrix.append("".join(values))
        print(f"{m} {n}   {r:<5} {c:<5} {'/'.join(matrix)}")


def extension_audit():
    # For m <= 6 the explicit formulas for all n >= 8 insert an arbitrary
    # number of identical central columns. The outer four at each end
    # already meet every row, so inserting columns cannot change H.
    print("m     mask    extra_vertical_cost    extra_demand    extra_moves")
    for m, b in enumerate((0,0,0,2,17,33), start=1):
        a = witness(m,8)
        for side in (a[:4],a[4:]):
            assert all(any(x & (1 << i) for x in side) for i in range(m))
        r,c = words(m,8)
        cost = losses(m,[b])[1]
        assert cost == int(c[-1])
        assert 4*m-cost == formula(m,9)-formula(m,8)
        for t in (0,1,2,3,9):
            assert words(m,8+t) == (r,c)
            assert witness(m,8+t) == a[:4] + [b]*t + a[4:]
        print(f"{m} {b:8} {cost:22} {int(c[-1]):15} {4*m-cost:14}")


def audit():
    if not __debug__:
        raise SystemExit("Checks require Python without -O.")
    print("RECTANGULAR ROOK MOBILITY")
    print("Exact integer verification, no floating point or external solvers.")
    print()
    print("Local bounds from the monotonicity argument in Proof.md")
    print("m n0  R     C     rows of bounds")
    reduced_tables()
    print()
    print("Independent dimension truncation check (Proof.md)")
    print("m n   R     C     sum_demands   horizontal_gaps   vertical_cost   moves")
    total = 0
    for m in range(1, 10):
        for n in range(m, 10):
            d = certificate(m, n)
            total += m*n
            r, c = words(m,n)
            a = witness(m, n)
            assert len(a) == n and all(0 <= x < (1 << m) for x in a)
            h, v = losses(m, a)
            f = moves(m,a)
            assert d == h + v and f == 4*m*n-d == formula(m,n), (m,n,d,h,v,f)
            print(f"{m} {n}   {r:<5} {c:<5} {d:11} {h:17} {v:15} {f:7}")
    print(f"PASS: {comb(10,2)} board sizes, {total} cell inequalities.")
    print()
    print("Direct exhaustive move counts for every rectangle of area <= 16, up to transpose")
    print("m n    placements     maximum    maximizing_placements")
    searched = 0
    for m in range(1, 5):
        for n in range(m, 16//m + 1):
            best, count = exhaustive(m,n)
            searched += 1 << (m*n)
            print(f"{m} {n:<2} {1 << (m*n):12} {best:11} {count:24}")
    print(f"PASS: {searched} labeled placements. No symmetry reduction within a board.")
    print()
    print("Width extension for boards with at most six rows")
    extension_audit()
    print()
    print("Additional checks independent of the finite reduction")
    boards = {(m,n) for m in range(1, 41) for n in range(m, 41)}
    boards.update((m, n) for m in (1,2,3,4,5,6,7,9,13) for n in (51,100,101,257))
    for m,n in sorted(boards):
        a = witness(m,n)
        assert len(a) == n and all(0 <= x < (1 << m) for x in a)
        d = certificate(m,n)
        assert d == sum(losses(m,a))
        assert moves(m,a) == 4*m*n-d == formula(m,n)
    print(f"PASS: {len(boards)} boards, including every 1 <= m <= n <= 40.")
    print()
    print("All checks passed.")


if __name__ == "__main__":
    audit()
