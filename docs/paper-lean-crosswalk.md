# Paper-to-Lean correspondence

This map accompanies Table 1 in §6 of *Exact sampling thresholds and separation margins in peak-normalized fractional relaxation*, by Renato Socodato. It describes the Lean code distributed as Online Resource 1 at [release v1.0.0](https://github.com/renatosocodato/moment-margin/releases/tag/v1.0.0), commit `6ae39f500ee5ef03c9816a92eed8eb536ccb11f9`.

## Main statements

| Article | Declaration | Hypotheses and conclusion |
| --- | --- | --- |
| §3, corner minimization | [`ManuscriptAudit.alternating_corner_spec`](../lean/StatementAudit.lean#L58) | For nonnegative nodes and a nonnegative radius, the corner is feasible and minimizes the increment functional, with any fixed pair of endpoints. |
| §3, corner equality | [`ManuscriptAudit.alternating_corner_spec`](../lean/StatementAudit.lean#L58), equality clause | If all nodes are positive, equality requires the corner. |
| §6, corner checks | [`ManuscriptAudit.zero_node_nonuniqueness`](../lean/StatementAudit.lean#L84), [`ManuscriptAudit.reverse_parity_fails`](../lean/StatementAudit.lean#L102) | Two exact checks at one mode and radius 1/12 exhibit a tie for a zero node and a strict loss with reversed parity. |
| §3, exclusion | [`UniformSharp.excludes`](../lean/UniformSharp.lean#L22) | At nonnegative radius, positive definiteness of the Hankel matrix at the alternating corner excludes all atomic rivals in the box. |
| §3, sharp threshold | [`UniformSharp.sharp_box`](../lean/UniformSharp.lean#L47) | For positive mode count and initially positive definite Hankel and localizing matrices, the least positive Hankel determinant zero gives the unique closest rival in the atomic model. A target and some rival error box overlap exactly at or above half the radius. |
| §3, first singularity and realization | [`MachineCheckedBoundary.first_singular_realized`](../lean/MachineCheckedBoundary.lean#L15) | Under the same initial matrix hypotheses and with positive grid spacing, the localizing matrix remains positive definite at the first Hankel singularity. Exactly the specified number of interior nodes yield distinct finite positive rates and positive amplitudes. |
| §3, Hausdorff criterion | [`HausdorffCriterion.hausdorff_iff`](../lean/HausdorffCriterion.lean#L125) | Joint positive semidefiniteness is equivalent to finite positive atomic representation on the closed unit interval through order 2n. The zero sequence has empty support. |
| §3, initial positivity | [`UniformSharp.target_positive`](../lean/UniformSharp.lean#L97) | A finite measure on the closed unit interval with infinite support and the specified moments makes both initial matrices positive definite. |
| §3, boundary uniqueness | [`BoundaryUniqueness.unique_rival_of_card_le`](../lean/BoundaryUniqueness.lean#L120) | If the corner has n positive nodes and positive weights, any reading vector in the box represented by at most n nonnegative nodes has the same reading vector as the corner. |
| §4, half-order bracket | [`CaputoVerified.analytic_half_radius`](../lean/CaputoVerified.lean#L20) | The analytic samples give a least positive Hankel determinant zero, with half that value strictly between 0.0002375392080 and 0.00023753920805. |

## Supporting declarations

- The corner result uses the sign, minimization, and equality results in [`AlternatingCorner.lean`](../lean/AlternatingCorner.lean). [`RivalExclusion.lean`](../lean/RivalExclusion.lean) relates exclusion to the polynomial vanishing at the nodes.
- The Hausdorff proof uses [`MarkovLukacs.interval_nonneg_certificate`](../lean/MarkovLukacs.lean), [`HausdorffDual.compact_moment_hull` and `finite_atomic_of_polynomialPositive`](../lean/HausdorffDual.lean), and [`AtomicAggregation.aggregate_moments`](../lean/AtomicAggregation.lean).
- The half-order certificate uses the integral-defined error function and its series bounds in [`CaputoErfIdentity.lean`](../lean/CaputoErfIdentity.lean), the Taylor and Machin enclosures in [`CaputoExpBound.lean`](../lean/CaputoExpBound.lean) and [`CaputoPiBound.lean`](../lean/CaputoPiBound.lean), and the five-sample bounds in [`CaputoMomentAssembly.lean`](../lean/CaputoMomentAssembly.lean). [`CaputoBracket.lean`](../lean/CaputoBracket.lean), [`CaputoUniformLink.lean`](../lean/CaputoUniformLink.lean) and [`CaputoRational.lean`](../lean/CaputoRational.lean) connect these to the first-root bracket and its half-radius.

## Conventions and scope

The uniform-grid result has fixed endpoints 0 and 1 and uses componentwise error bounds after normalization, equivalent to a sup-norm bound. The rival representation uses at most n atomic nodes on the closed unit interval with nonnegative weights. The article identifies this representation with the closure of the physical rivals and proves the admissibility and uniqueness of the common record at equality.

In the half-order example, the code defines the error function by the Gaussian integral. Its five inputs are the values of g(j) = exp(j) erfc(sqrt(j)). The four free readings are (1 − g(j)) / (1 − g(5)). The article proves the arbitrary-time theorem, the link to physical rivals and the identification of the Caputo initial-value problem with this analytic response.

## Verification

The released code pins Lean 4.32.0 and Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`. The recorded run of [`verify.sh`](../lean/verify.sh) completed 3090 build jobs without warnings or `sorryAx`. It rechecked all 27 project modules with `leanchecker`. All 59 axiom reports listed `propext`, `Classical.choice` and `Quot.sound`. The separately reported replay at `36afffa` used the same Lean sources. The Python calculation is a separate replay in Online Resource 2.
