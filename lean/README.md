# Online Resource 1. Lean verification of uniform-grid relaxation tests

- **Article:** Exact sampling thresholds and separation margins in peak-normalized fractional relaxation
- **Journal:** Fractional Calculus and Applied Analysis
- **Author and corresponding author:** Renato Socodato (renato.socodato@ibmc.up.pt)
- **Affiliation:** Institute of Research and Innovation in Health (i3S) and Institute for Molecular and Cell Biology (IBMC), University of Porto, Rua Alfredo Allen 208, 4200-135 Porto, Portugal

## Checked statements

- `UniformSharp.sharp_box` covers normalized uniform-grid readings, with fixed endpoints and finitely atomic rivals with at most n nodes in [0,1]. The least positive Hankel singularity gives the unique closest rival reading and the exact overlap radius r/2.
- `MachineCheckedBoundary.first_singular_realized` shows that the boundary reading is attained by exactly n distinct positive finite rates and positive amplitudes, for any positive grid spacing.
- `HausdorffCriterion.hausdorff_iff` proves the even truncated Hausdorff criterion, including singular matrices and the zero moment sequence. It uses the degree-bounded Markov–Lukács decomposition, compactness of a finite moment hull, and separation.
- `UniformSharp.target_positive` supplies the initial strict matrix inequalities from a finite interval-supported target measure with infinite support, whose moments agree through degree 2n.
- `StatementAudit.lean` checks the reading-coordinate statement of the alternating-corner lemma and the two exact counterexamples for zero nodes and reversed parity.

The manuscript provides the physical observation model, the representation of the normalized rival closure, and the arbitrary-time sampling theorem. The Lean theorems here concern the uniform-grid moment formulation. The paper also supplies the identification of the Caputo differential equation with its analytic step response.

## The half-order example

`CaputoVerified.analytic_half_radius` gives the exact two-sided radius enclosure
(0.0002375392080, 0.00023753920805) for half the first positive uniform-grid
Hankel determinant zero of the five specified analytic readings. The proof
derives the sample intervals from the Gaussian integral for erf, Taylor bounds
for the exponential, and Machin's formula for pi. The subsequent arithmetic
and the first-zero argument have separate statements. Online Resource 2
contains the companion Python calculation.

## Build and verify

With Elan and network access to fetch the pinned dependencies, extract the archive, enter the `lean/` directory and run:

```sh
awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u | xargs lake exe cache get
bash verify.sh
```

The project pins Lean 4.32.0, Mathlib, and its transitive dependencies. The verification script builds all default targets, checks the reported axioms, and replays project declarations using their fixed compiled imports. For a fresh-environment replay of the uniform-grid theorem and its imports, run `lake env leanchecker --fresh --verbose UniformSharp`.

The MIT license applies to the Lean project source and supporting software files. Mathlib and Lean are used as dependencies under their respective licenses.
