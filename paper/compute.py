"""Solve the example faces by elimination and check all exchanges."""

# Standard Library
from fractions import Fraction as F

# First Party
from ouropen_emit import Emitter

CAP = F(3, 4)


def solve(rows):
    for i, row in enumerate(rows):
        pivot = row[i]
        row[:] = [x / pivot for x in row]
        for j, other in enumerate(rows):
            if i != j:
                other[:] = [a - other[i] * b for a, b in zip(other, row)]
    return [row[-1] for row in rows]


def portfolio(cov, mu, t, fixed):
    free = [i for i in range(3) if i not in fixed]
    rows = []
    for i in free:
        rhs = t * mu[i] - sum(cov[i][k] * x for k, x in fixed.items())
        rows.append([F(cov[i][k]) for k in free] + [F(1), rhs])
    rows.append([F(1)] * len(free) + [F(0), F(1) - sum(fixed.values())])
    weights = dict(fixed)
    weights.update(zip(free, solve(rows)[:-1]))
    return [weights[i] for i in range(3)]


def main():
    out = Emitter()
    half = F(1, 2)
    neg = ((1, 0, 0), (0, 1, -half), (0, -half, 1))
    pos = ((9, 3 * half, 0), (3 * half, 1, 0), (0, 0, 9))
    step = F(1, 2 * 5)
    cases = [(neg, (0, 5, -1), F(1, 8), step / 4, 2),
             (pos, (F(9, 8), CAP, F(9, 4)), F(1), step, 0)]
    for k, (cov, mu, center, gap, bound) in enumerate(cases):
        for j in range(3):
            time = center + (j - 1) * gap
            fixed = {1: CAP} if j == bound else {}
            if j == 1:
                fixed = {0: F(0), 1: CAP}
            w = portfolio(cov, mu, time, fixed)
            g = [time * m - sum(x * y for x, y in zip(row, w))
                 for row, m in zip(cov, mu)]
            lower = min(v for x, v in zip(w, g) if x > 0)
            upper = max(v for x, v in zip(w, g) if x < CAP)
            name = f'case{k}point{j}'
            out.check(name, min(w) >= 0 and max(w) <= CAP
                      and sum(w) == 1 and lower >= upper
                      and (w[0] == 0) == (j == 1))
            out.emit(name + 'time', time, note='Risk tolerance')
            for i, x in enumerate(w):
                out.emit(name + f'asset{i}', x, note='Optimal weight')
    out.save()


if __name__ == '__main__':
    main()
