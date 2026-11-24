"""Rational certificate for the sharp five-reading normalized error radius."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
spec = spec_from_file_location("rational_moments", ROOT / "08b_intervalos_racionais.py")
arithmetic = module_from_spec(spec)
spec.loader.exec_module(arithmetic)
I = arithmetic.I


def certify(moment_intervals):
    response = [1 - I(*bounds) for bounds in moment_intervals]
    normalized = [I(0), *(value / response[5] for value in response[1:5]), I(1)]
    increments = [b - a for a, b in zip(normalized, normalized[1:])]
    lo, hi = map(Fraction, ("0.0004750784160", "0.0004750784161"))

    def along_corner(radius):
        return [value + radius * slope
                for value, slope in zip(increments, (-1, 2, -2, 2, -1))]

    def determinant(radius):
        moments = along_corner(I(radius))
        return arithmetic.det3([[moments[i + j] for j in range(3)] for i in range(3)])

    def leading_minors(a, b, c):
        return [a, a * c - b * b]

    a0, b0, c0, _, _ = increments
    original = leading_minors(a0, b0, c0) + [determinant(0)]
    assert all(v.lo > 0 for v in original)

    det_left, det_right = determinant(lo), determinant(hi)
    assert det_left.lo > 0 and det_right.hi < 0

    a, b, c, d, _ = along_corner(I(lo, hi))
    shifted = leading_minors(b, c, d)
    complement = leading_minors(a - b, b - c, c - d)
    assert all(v.lo > 0 for v in shifted + complement)
    return {
        "target_hankel_leading_minors": [arithmetic.outward(v) for v in original],
        "distance_bracket": arithmetic.outward(I(lo, hi)),
        "two_sided_radius_bracket": arithmetic.outward(I(lo / 2, hi / 2)),
        "determinant_at_bracket_ends": [arithmetic.outward(v, 21) for v in (det_left, det_right)],
        "shifted_leading_minors": [arithmetic.outward(v) for v in shifted],
        "complement_leading_minors": [arithmetic.outward(v) for v in complement],
    }


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "08b_intervalos_racionais.json"
    print(json.dumps(certify(json.loads(source.read_text())["moment_intervals"]), indent=2))
