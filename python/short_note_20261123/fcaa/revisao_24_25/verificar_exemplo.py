"""Replay the rational inputs and verify the sharp certificate and exact examples."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

parser = ArgumentParser(description=__doc__)
parser.add_argument("--manuscript", type=Path, help="also compare against local manuscript Markdown")
args = parser.parse_args()
if not __debug__:
    raise SystemExit("Run without Python optimization to enable certificate checks.")

here = Path(__file__).resolve().parent
base = here.parents[2]
sys.path.insert(0, str(here.parent))
from sharp_certificate import certify

scripts = ("08b_intervalos_racionais.py", "14_caixas_erro.py")
with tempfile.TemporaryDirectory(prefix="fcaa-check-") as run:
    temporary = Path(run)
    for source in scripts:
        shutil.copyfile(base / source, temporary / source)
    for script in scripts:
        subprocess.run([sys.executable, str(temporary / script)], check=True,
                       stdout=subprocess.DEVNULL, timeout=25)
        artifact = script.replace(".py", ".json")
        assert (temporary / artifact).read_bytes() == (base / artifact).read_bytes(), artifact
    intervals = json.loads((temporary / "08b_intervalos_racionais.json").read_text())
    boxes = json.loads((temporary / "14_caixas_erro.json").read_text())

certificate = certify(intervals["moment_intervals"])
assert certificate == json.loads((here.parent / "output" / "sharp_certificate.json").read_text())

values = json.loads((here.parent / "paper_values.json").read_text())
for field in ("distance_bracket", "two_sided_radius_bracket"):
    assert tuple(map(F, values[field])) == tuple(map(F, certificate[field])), field
assert tuple(map(F, values["abstract_radius_bracket"])) == tuple(map(F, values["two_sided_radius_bracket"]))
left_bound, right_bound = map(F, values["determinant_bounds"])

det_left, det_right = (tuple(map(F, bounds)) for bounds in certificate["determinant_at_bracket_ends"])
assert det_left[0] > left_bound > 0
assert det_right[1] < right_bound < 0

# During manuscript production, also check the private working source.
if args.manuscript is not None:
    manuscript = args.manuscript.read_text()
    match = re.search(r"r_-=([\d.]+)\$ and \$r_\+=([\d.]+)", manuscript)
    assert match is not None
    assert tuple(map(F, match.groups())) == tuple(map(F, certificate["distance_bracket"]))
    match = re.search(r"\\varepsilon_\*\\in\(([\d.]+),\\,([\d.]+)\)", manuscript)
    assert match is not None
    assert tuple(map(F, match.groups())) == tuple(map(F, certificate["two_sided_radius_bracket"]))
    abstract = manuscript.split("## Abstract\n\n", 1)[1].split("\n\n## 1.", 1)[0]
    match = re.search(r"between \$([\d.]+)\$ and \$([\d.]+)\$", abstract)
    assert match is not None
    assert tuple(map(F, match.groups())) == tuple(map(F, certificate["two_sided_radius_bracket"]))
    match = re.search(r"greater than \$([\d.]+)\\times10\^\{(-\d+)\}\$, and at .* less than \$(-[\d.]+)\\times10\^\{(-\d+)\}\$", manuscript)
    assert match is not None
    left, left_exponent, right, right_exponent = match.groups()
    assert F(left) * F(10) ** int(left_exponent) == left_bound
    assert F(right) * F(10) ** int(right_exponent) == right_bound

historical_box = next(x for x in boxes["cases"]["free"]["tested"] if F(x["radius"]) == F(1, 10000))
assert historical_box["positive_certified"]

# Independent exact illustration of the count and prefix-specific divisor:
# two target rates at x=1/4, 3/4, sampled at t=1, 2, 4 against one mode.
def target(t):
    return 1 - (F(1, 4)**t + F(3, 4)**t)/2

calibrated_node = 1 - target(1)
assert 1-calibrated_node**2 != target(2)
node = target(2)/target(1)-1
amplitude = target(1)/(1-node)
assert (node, amplitude) == (F(3, 8), F(4, 5))
assert tuple(amplitude * (1-node**j) for j in (1, 2)) == tuple(map(target, (1, 2)))
assert target(4) - amplitude*(1-node**4) == F(57, 1024)
assert (1-node)/(1-node**2) == target(1)/target(2)
assert (1-node)/(1-node**4) != target(1)/target(4)

# Separate exact uniform-grid check with one mode at x=1/2 and a known
# nearest rival. Reverse the prescribed corner displacement to form u.
r = F(1, 100)
corner = (F(4, 7), F(2, 7), F(1, 7))
d0, d1, d2 = (corner[0] + r, corner[1] - 2*r, corner[2] + r)
assert d0 > 0 and d0*d2-d1*d1 > 0 and d1-d2 > 0
assert corner[0]*corner[2]-corner[1]**2 == 0 and corner[1] > corner[2] > 0
# The determinant decreases to zero at r, with no earlier singularity.
assert d0*d2-d1**2 == r*(d0+d2+4*d1) + 3*r*r
print("Replay passed: historical JSON identical, sharp radius and two exact controls verified.")
