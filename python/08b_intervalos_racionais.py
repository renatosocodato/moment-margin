#!/usr/bin/env python3
"""Finite rational interval evaluation of the prespecified moment certificates."""
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
import json
import resource
import signal

class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        b = as_i(other)
        return I(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_i(other))

    def __rsub__(self, other):
        return as_i(other) - self

    def __mul__(self, other):
        b = as_i(other)
        vals = [self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi]
        return I(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = as_i(other)
        assert b.lo > 0 or b.hi < 0
        return self * I(1 / b.hi, 1 / b.lo)


def as_i(x):
    return x if isinstance(x, I) else I(x)


def atan_reciprocal(inv, n=40):
    x = F(1, inv)
    total = sum(((-1)**k * x**(2*k+1) / (2*k+1) for k in range(n)), F(0))
    next_total = total + (-1)**n * x**(2*n+1) / (2*n+1)
    return I(min(total, next_total), max(total, next_total))


def sqrt_interval(a, digits=40):
    assert a.lo >= 0
    scale = 10**digits
    def lower(v):
        return F(isqrt(v.numerator * scale**2 // v.denominator), scale)
    return I(lower(a.lo), lower(a.hi) + F(1, scale))


def exp_integer(n, terms=80):
    total = sum((F(n**k, factorial(k)) for k in range(terms+1)), F(0))
    first = F(n**(terms+1), factorial(terms+1))
    upper_remainder = first / (1 - F(n, terms+2))
    return I(total, total + upper_remainder)


def erf_series(n, terms=80):
    # erf(sqrt(n)) = 2 sqrt(n)/sqrt(pi) times this alternating series.
    # For the tail from k=terms onward, n/(k+1)<1 and its terms decrease.
    total = sum((F((-n)**k, factorial(k)*(2*k+1)) for k in range(terms)), F(0))
    next_total = total + F((-n)**terms, factorial(terms)*(2*terms+1))
    return I(min(total, next_total), max(total, next_total))


def det3(a):
    return (a[0][0]*a[1][1]*a[2][2] + a[0][1]*a[1][2]*a[2][0]
            + a[0][2]*a[1][0]*a[2][1] - a[0][2]*a[1][1]*a[2][0]
            - a[0][1]*a[1][0]*a[2][2] - a[0][0]*a[1][2]*a[2][1])


def outward(v, digits=15):
    scale = 10**digits
    lo = v.lo.numerator * scale // v.lo.denominator
    hi = -((-v.hi.numerator * scale) // v.hi.denominator)
    def fmt(q):
        sign = '-' if q < 0 else ''
        q = abs(q)
        return f'{sign}{q // scale}.{q % scale:0{digits}d}'
    return [fmt(lo), fmt(hi)]


def main():
    signal.alarm(60)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
    except (OSError, ValueError):
        pass

    pi = 16*atan_reciprocal(5) - 4*atan_reciprocal(239)
    sqrt_pi = sqrt_interval(pi)
    m = [I(1)]
    for n in range(1, 6):
        erf = 2 * sqrt_interval(I(n)) / sqrt_pi * erf_series(n)
        m.append(exp_integer(n) * (1 - erf))
    d = [m[j] - m[j+1] for j in range(5)]
    H = [[m[i+j] for j in range(3)] for i in range(3)]
    G = [[d[i+j] for j in range(3)] for i in range(3)]
    det_h, det_g = det3(H), det3(G)
    minor_h = m[0]*m[2] - m[1]*m[1]
    minor_g = d[0]*d[2] - d[1]*d[1]
    assert all(v.lo > 0 for v in [det_h, det_g, minor_h, minor_g])
    results = {
        'method': 'exact rational intervals; 40-term Machin and 80-term exponential/erf tails',
        'decimal_endpoints_rounded_outward': True,
        'moment_intervals': [outward(v) for v in m],
        'det_h': outward(det_h), 'det_g': outward(det_g),
        'known_guaranteed_separation_epsilon_below': outward(det_h / 16),
        'free_guaranteed_separation_epsilon_below': outward(det_g / 82),
        'known_witness_discrepancy': outward(det_h / minor_h),
        'free_witness_discrepancy': outward(det_g / minor_g),
        'known_ambiguity_epsilon_at_or_above': outward(det_h / minor_h / 2),
        'free_ambiguity_epsilon_at_or_above': outward(det_g / minor_g / 2),
    }
    # The high-precision illustration is optional. The rational proof above
    # depends only on elementary series and exact arithmetic.
    illustration = Path(__file__).with_name('03_exemplo_momentos.json')
    if illustration.is_file():
        prior = json.loads(illustration.read_text())
        for value, enclosure in [(prior['known_plateau']['hankel_determinant'], det_h),
                                 (prior['unknown_plateau']['increment_hankel_determinant'], det_g),
                                 (prior['known_plateau']['sample_differences_y_rival_minus_fractional'][3], det_h/minor_h),
                                 (str(-F(prior['unknown_plateau']['sample_differences_y_rival_minus_fractional'][4])), det_g/minor_g)]:
            # Prior values were rounded to 35 significant digits and need not lie in
            # an unrounded, much tighter rational interval. Compare displayed values
            # only with the separately rounded-outward 15-place reporting enclosure.
            lo, hi = map(F, outward(enclosure))
            assert lo <= F(value) <= hi
    Path(__file__).with_name('08b_intervalos_racionais.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
