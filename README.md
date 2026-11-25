# Moment Margin · Models from Moments

Software and verification materials for *Exact sampling thresholds and separation margins in peak-normalized fractional relaxation*, by Renato Socodato.

- [Online Resource 1](lean/README.md) contains Lean 4 proofs of the alternating-corner lemma and the sharp uniform-grid theorem in the atomic moment model, including first-singularity realization. It also verifies the half-order example's analytic enclosures and the first Hankel root bracket.
- [Online Resource 2](python/README.txt) reproduces the rational certificate and runs the two exact controls using the Python standard library.

The [paper-to-Lean correspondence](docs/paper-lean-crosswalk.md) maps Table 1 in the article to the verified declarations, their hypotheses and their scope.

The proofs of the arbitrary-time result, the normalized physical rival closure, and the identification of the analytic response with the Caputo initial-value problem are in the article.

The journal archives are exported at the same tag. Rebuild them from the repository root with `bash package.sh v1.0.0`. The two ZIPs are independently usable. See the attached `SHA256SUMS` to check the release files.

Project software is licensed under MIT. Lean and Mathlib retain their respective licenses.
