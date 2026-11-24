#!/usr/bin/env python3
"""One prespecified list of rational Hankel-box certificates."""
from fractions import Fraction as F
from pathlib import Path
import json
import resource
import signal

signal.alarm(60)
try:
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
except (OSError, ValueError):
    pass


class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, b):
        b = wrap(b)
        return I(self.lo+b.lo, self.hi+b.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-wrap(b))

    def __mul__(self, b):
        b = wrap(b)
        z = [self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi]
        return I(min(z), max(z))


def wrap(x):
    return x if isinstance(x, I) else I(x)


def widen(x, delta):
    return I(x.lo-delta, x.hi+delta)


def det3(z):
    a = [[z[i+j] for j in range(3)] for i in range(3)]
    return (a[0][0]*a[1][1]*a[2][2] + a[0][1]*a[1][2]*a[2][0]
            + a[0][2]*a[1][0]*a[2][1] - a[0][2]*a[1][1]*a[2][0]
            - a[0][1]*a[1][0]*a[2][2] - a[0][0]*a[1][2]*a[2][1])


def decimal_lower(q, digits=18):
    scale = 10**digits
    z = q.numerator*scale // q.denominator
    sign = '-' if z < 0 else ''
    z = abs(z)
    return f'{sign}{z//scale}.{z%scale:0{digits}d}'


p = Path(__file__).parent
prior = json.loads((p/'08b_intervalos_racionais.json').read_text())
m = [I(*endpoints) for endpoints in prior['moment_intervals']]
d = [m[i]-m[i+1] for i in range(5)]
radii = [F(x) for x in ['0.01','0.005','0.002','0.001','0.0005','0.0002',
                          '0.0001','0.00005','0.00002','0.00001','0.000005',
                          '0.000002','0.000001','0.0000001']]
result = {'scope': 'fixed alpha=1/2, unit step, known onset and baseline; exact rational intervals',
          'one_sided_error': 'epsilon < delta/2 is sufficient for two error boxes to be disjoint',
          'cases': {}}
for name in ('known', 'free'):
    cases = []
    for r in radii:
        entries = ([m[0]]+[widen(m[i], r) for i in range(1, 5)] if name == 'known'
                   else [widen(d[0], r)]+[widen(d[i], 2*r) for i in range(1, 5)])
        interval = det3(entries)
        cases.append({'radius': str(r), 'determinant_lower_floor': decimal_lower(interval.lo),
                      'positive_certified': interval.lo > 0})
    positives = [r for r, case in zip(radii, cases) if case['positive_certified']]
    largest = max(positives) if positives else None
    result['cases'][name] = {'tested': cases, 'largest_certified_radius': str(largest) if largest else None,
                             'epsilon_below': str(largest/2) if largest else None}
(p/'14_caixas_erro.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
