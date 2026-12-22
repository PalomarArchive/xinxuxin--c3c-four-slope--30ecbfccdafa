"""Independent enclosure of the Table 1 rate in Theorem 1.1.

Compute entropies in nats from integer histograms. Each logarithm is the
difference of logarithms of integers. Decimal.ln is correctly rounded to
nearest, so the two adjacent decimals enclose its exact value. Everything
after this step uses exact fractions, including the final decimal bounds.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q


def log_integer(n, upper):
    if n == 1:  # Exact zero. Its adjacent decimals depend on the exponent limit.
        return Q(0)
    with localcontext() as ctx:
        ctx.prec = 80
        value = Decimal(n).ln()
        return Q(value.next_plus() if upper else value.next_minus())


def log(x, upper):
    return log_integer(x.numerator, upper) - log_integer(x.denominator, not upper)


def entropy(counts, upper):
    total = sum(counts)
    return log(total, upper) - sum(
        Q(n, total) * log(n, not upper) for n in counts
    )


# Table 1 in row order, including the stated mass of the zero triple.
TABLE = [
    (0, -1, 0, 43036), (0, 1, 0, 4573659687),
    (1, 0, 0, 6624438541560205), (1, 1, 0, 1699209864359),
    (0, 0, 1, 73067), (0, 1, 1, 1494832),
    (1, 0, 1, 56540717), (0, 0, 0, 993373857616764097),
]


def histograms():
    columns = [{} for _ in range(7)]
    assert len({row[:3] for row in TABLE}) == len(TABLE) == 8
    assert all(n > 0 for *_, n in TABLE) and sum(row[-1] for row in TABLE) == 10**18
    for w, i, j, n in TABLE:
        for b in range(2):
            y = (w + b) % 2
            a = 2*i if b == 0 else 1 - 2*i
            t = 2*j if y == 0 else 1 - 2*j
            # Recover E from the target, then check the piecewise formula.
            e, rem = divmod(a - 2*t + b, 2 - 4*b)
            assert rem == 0 and e == i - 2*j + w*(4*j - 1)
            assert (a % 2, t % 2, (a+t) % 2) == (b, y, w)
            for col, key in zip(columns, (i, j, w, e, a-t, (w, i, j), e % 2)):
                col[key] = col.get(key, 0) + n
    for k in (0, 1, 3):
        assert len({(2*z) % 5 for z in columns[k]}) == len(columns[k])
    return columns


def profile(cols, upper):
    i, j, w, e, diff, joint, parity = [entropy(c.values(), upper) for c in cols]
    u, x, gamma = [Q(n, 10**18) for n in
                   (-13359166646507, 19347090633174416, 1821457291947134349)]
    bit = log(2, upper)
    residues = (bit+i, bit+j, w+e, diff, bit+e, bit+joint)
    variance = (1+u, 1-u, 2-2*x, 2+2*x, 5-3*u+4*x, 1-u*u-x*x)
    values = [h + gamma*log(v, upper)/2 for h, v in zip(residues, variance)]
    return values, (i, j, w, e, joint, parity)


def main():
    cols = histograms()
    low, h = profile(cols, False)
    high, H = profile(cols, True)
    assert max(H[0], H[1], H[4]-h[2], H[3]-h[5]) < h[3]/2
    assert all(a <= b for a, b in zip(low, high))
    assert low[0] > max(high[1:4])
    m, d, j = low[0], low[4], low[5]
    M, D, J = high[0], high[4], high[5]
    assert d > M and 2*m > J and m+d-J > 0
    # Bound numerator and denominator separately, both positive.
    lo, hi = (2*d-J)/(M+D-j), (2*D-j)/(m+d-J)
    c = Q("1.699226404943128")
    assert lo-c > Q(21, 10**17)
    assert Q("1.699226404943128216624") <= lo <= hi <= Q("1.699226404943128216625")
    print("Table 1: 8 masses, 16 digit cases, decoding inequalities passed.")
    print("M_* = s_*, D_* > M_*, 2 M_* > J_*.")
    scale = 10**24
    print("Phi_* in [1.%024d, 1.%024d]" %
          ((lo-1)*scale//1, -((1-hi)*scale//1)))
    print("PASS: Phi_* - 1.699226404943128 > 2.1e-16.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate assertions.")
    main()
