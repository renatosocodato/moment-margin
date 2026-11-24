import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Square factors at interior zeros of nonnegative polynomials

After division by the first linear factor, the quotient has opposite weak
signs on the two sides of the zero. Continuity forces a second linear factor.
The remaining quotient is nonnegative throughout the original closed interval.
-/

open Polynomial Set

namespace IntervalFactors

private theorem extend_closed {l u : ℝ} (hlu : l < u) {s : Set ℝ}
    (hs : IsClosed s) (h : Ioo l u ⊆ s) : Icc l u ⊆ s := by
  rw [← closure_Ioo hlu.ne]
  exact closure_minimal h hs

/-- An interior zero of a real polynomial nonnegative on a closed interval
admits a square factor with a quotient nonnegative on the entire interval. -/
theorem interior_root_square_factor {l u a : ℝ} {p : ℝ[X]}
    (ha : a ∈ Ioo l u) (hp : ∀ x ∈ Icc l u, 0 ≤ p.eval x) (hz : p.IsRoot a) :
    ∃ q : ℝ[X], p = (X - C a)^2 * q ∧ ∀ x ∈ Icc l u, 0 ≤ q.eval x := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hz
  have hprod (x : ℝ) (hx : x ∈ Icc l u) : 0 ≤ (x - a) * g.eval x := by
    simpa [hg] using hp x hx
  have hleft : Icc l a ⊆ {x | g.eval x ≤ 0} := by
    apply extend_closed ha.1 (isClosed_le g.continuous continuous_const)
    intro x hx
    exact nonpos_of_mul_nonneg_right (hprod x ⟨hx.1.le, (hx.2.trans ha.2).le⟩)
      (sub_neg.mpr hx.2)
  have hright : Icc a u ⊆ {x | 0 ≤ g.eval x} := by
    apply extend_closed ha.2 (isClosed_le continuous_const g.continuous)
    intro x hx
    exact nonneg_of_mul_nonneg_right (hprod x ⟨(ha.1.trans hx.1).le, hx.2.le⟩)
      (sub_pos.mpr hx.1)
  have hgroot : g.IsRoot a :=
    le_antisymm (hleft ⟨ha.1.le, le_rfl⟩) (hright ⟨le_rfl, ha.2.le⟩)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hgroot
  have heq : p = (X - C a)^2 * q := by rw [hg, hq, pow_two, mul_assoc]
  have haway (x : ℝ) (hx : x ∈ Icc l u) (hne : x ≠ a) : 0 ≤ q.eval x := by
    have h : 0 ≤ (x - a)^2 * q.eval x := by simpa [heq] using hp x hx
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  refine ⟨q, heq, fun x hx => ?_⟩
  by_cases he : x = a
  · subst x
    have hnonneg : Icc a u ⊆ {x | 0 ≤ q.eval x} := by
      apply extend_closed ha.2 (isClosed_le continuous_const q.continuous)
      intro x hx
      exact haway x ⟨(ha.1.trans hx.1).le, hx.2.le⟩ hx.1.ne'
    exact hnonneg ⟨le_rfl, ha.2.le⟩
  · exact haway x hx he

end IntervalFactors
