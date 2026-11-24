import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Removing oriented linear factors outside an interval

A root at or to the left of a closed interval contributes the factor X−a.
A root at or to the right contributes a−X. With these orientations the
quotient stays nonnegative, including at a root equal to an endpoint.
-/

open Polynomial Set

namespace IntervalExternalFactors

private theorem quotient_nonneg {l u : ℝ} (hlu : l < u) {p f q : ℝ[X]}
    (hp : ∀ x ∈ Icc l u, 0 ≤ p.eval x) (h : p = f * q)
    (hf : ∀ x ∈ Ioo l u, 0 < f.eval x) : ∀ x ∈ Icc l u, 0 ≤ q.eval x := by
  have hi : Ioo l u ⊆ {x | 0 ≤ q.eval x} := by
    intro x hx
    have hprod := hp x ⟨hx.1.le, hx.2.le⟩
    rw [h, eval_mul] at hprod
    exact nonneg_of_mul_nonneg_right hprod (hf x hx)
  show Icc l u ⊆ {x | 0 ≤ q.eval x}
  rw [← closure_Ioo hlu.ne]
  exact closure_minimal hi (isClosed_le continuous_const q.continuous)

private theorem quotient_degree {p q f : ℝ[X]} (hp : p ≠ 0) (h : p = f*q)
    (hf : f.natDegree = 1) : q.natDegree + 1 = p.natDegree := by
  have hprod : f*q ≠ 0 := h ▸ hp
  obtain ⟨hf0, hq0⟩ := mul_ne_zero_iff.mp hprod
  rw [h, natDegree_mul hf0 hq0, hf, Nat.add_comm]

/-- Remove X−a when a≤l. For a nonzero polynomial the degree drops exactly one. -/
theorem left_root_factor {l u a : ℝ} {p : ℝ[X]} (hlu : l < u) (ha : a ≤ l)
    (hp : ∀ x ∈ Icc l u, 0 ≤ p.eval x) (hz : p.IsRoot a) :
    ∃ q : ℝ[X], p = (X-C a)*q ∧ (∀ x ∈ Icc l u, 0 ≤ q.eval x) ∧
      (p ≠ 0 → q.natDegree + 1 = p.natDegree) := by
  obtain ⟨q, heq⟩ := dvd_iff_isRoot.mpr hz
  refine ⟨q, heq, quotient_nonneg hlu hp heq ?_,
    fun hne => quotient_degree hne heq (natDegree_X_sub_C a)⟩
  intro x hx
  simpa only [eval_sub, eval_X, eval_C] using sub_pos.mpr (ha.trans_lt hx.1)

/-- Remove a−X when u≤a, keeping the quotient nonnegative even at a=u. -/
theorem right_root_factor {l u a : ℝ} {p : ℝ[X]} (hlu : l < u) (ha : u ≤ a)
    (hp : ∀ x ∈ Icc l u, 0 ≤ p.eval x) (hz : p.IsRoot a) :
    ∃ q : ℝ[X], p = (C a-X)*q ∧ (∀ x ∈ Icc l u, 0 ≤ q.eval x) ∧
      (p ≠ 0 → q.natDegree + 1 = p.natDegree) := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hz
  have heq : p = (C a-X)*(-g) := by rw [← neg_sub (X : ℝ[X]) (C a), neg_mul_neg, hg]
  have hdeg : (C a-X).natDegree = 1 := by rw [← neg_sub X (C a), natDegree_neg, natDegree_X_sub_C]
  refine ⟨-g, heq, quotient_nonneg hlu hp heq ?_, fun hne => quotient_degree hne heq hdeg⟩
  intro x hx
  simpa only [eval_sub, eval_X, eval_C] using sub_pos.mpr (hx.2.trans_le ha)

#print axioms left_root_factor
#print axioms right_root_factor

end IntervalExternalFactors
