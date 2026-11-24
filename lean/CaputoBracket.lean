import CaputoRational
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first Caputo corner-determinant zero

For five readings the determinant on the alternating ray is cubic with
negative cubic coefficient. Its quadratic coefficient is the negative
of a positive weighted sum of increments. The exact chord identity below
excludes an earlier zero without numerical interpolation.
-/

namespace CaputoBracket

open CaputoRational Set

/-- The Hankel determinant at the displaced reading corner. -/
noncomputable def rayDet (v : Five ℝ) (r : ℝ) : ℝ :=
  hankelDet (cornerIncrements v r)

private noncomputable def quadraticWeight (v : Five ℝ) : ℝ :=
  2*v.a + 4*v.b + 3*v.c + 4*v.d + 2*v.e

private theorem signed_chord (v : Five ℝ) (r t : ℝ) :
    r * rayDet v t =
      (r-t)*rayDet v 0 + t*rayDet v r +
      r*t*(r-t)*(quadraticWeight v + 2*(r+t)) := by
  unfold rayDet cornerIncrements hankelDet quadraticWeight
  ring

private theorem weight_nonneg (m : Five ℝ) (h : MomentBox m) :
    0 ≤ quadraticWeight (normalizedIncrements m) := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩
  norm_num [momentIn, momentLower] at h₁ h₂ h₃ h₄ h₅
  have he : 0 < 1 - m.e := by linarith
  have h₁' : 0 ≤ (1-m.a)/(1-m.e) := div_nonneg (by linarith) he.le
  have h₂' : (1-m.a)/(1-m.e) ≤ (1-m.b)/(1-m.e) :=
    div_le_div_of_nonneg_right (by linarith) he.le
  have h₃' : (1-m.b)/(1-m.e) ≤ (1-m.c)/(1-m.e) :=
    div_le_div_of_nonneg_right (by linarith) he.le
  have h₄' : (1-m.c)/(1-m.e) ≤ (1-m.d)/(1-m.e) :=
    div_le_div_of_nonneg_right (by linarith) he.le
  have h₅' : (1-m.d)/(1-m.e) ≤ 1 := (div_le_one he).mpr (by linarith)
  unfold quadraticWeight normalizedIncrements
  linarith

private theorem before_zero (v : Five ℝ) (hv : 0 ≤ quadraticWeight v)
    (h₀ : 0 < rayDet v 0) {r : ℝ} (hr : 0 < r) (hz : rayDet v r = 0)
    {t : ℝ} (ht : 0 ≤ t) (htr : t < r) : 0 < rayDet v t := by
  have hprod : 0 < r*rayDet v t := by
    rw [signed_chord, hz, mul_zero, add_zero]
    apply add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr htr) h₀)
    exact mul_nonneg (mul_nonneg (mul_nonneg hr.le ht) (sub_nonneg.mpr htr.le))
      (add_nonneg hv (mul_nonneg (by norm_num) (add_nonneg hr.le ht)))
  exact pos_of_mul_pos_right hprod hr.le

/-- For every tuple in the five analytic moment intervals, the first positive
zero of the Hankel determinant lies strictly inside the rational bracket.
The determinant is strictly positive at every earlier nonnegative radius. -/
theorem first_zero_in_bracket (m : Five ℝ) (h : MomentBox m) :
    let v := normalizedIncrements m
    ∃ r : ℝ, (rMinus : ℝ) < r ∧ r < (rPlus : ℝ) ∧ rayDet v r = 0 ∧
      ∀ t : ℝ, 0 ≤ t → t < r → 0 < rayDet v t := by
  let v := normalizedIncrements m
  have h₀ : 0 < rayDet v 0 := by
    simpa [rayDet, cornerIncrements, v] using (target_leading_minors m h).2.2
  obtain ⟨hL, hR⟩ := determinant_at_bracket_ends m h
  have hL' : 0 < rayDet v (rMinus : ℝ) := lt_trans (by norm_num) hL
  have hR' : rayDet v (rPlus : ℝ) < 0 := lt_trans hR (by norm_num)
  have hlr : (rMinus : ℝ) ≤ (rPlus : ℝ) := by norm_num [rMinus, rPlus]
  have hc : Continuous (rayDet v) := by
    unfold rayDet hankelDet cornerIncrements
    fun_prop
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hlr hc.continuousOn
    (show 0 ∈ Icc (rayDet v (rPlus : ℝ)) (rayDet v (rMinus : ℝ)) from ⟨hR'.le, hL'.le⟩)
  have hleft : (rMinus : ℝ) < r := lt_of_le_of_ne hr.1 (fun e => by rw [← e] at hz; linarith)
  have hright : r < (rPlus : ℝ) := lt_of_le_of_ne hr.2 (fun e => by rw [e] at hz; linarith)
  have hrpos : 0 < r := lt_trans (by norm_num [rMinus]) hleft
  exact ⟨r, hleft, hright, hz, fun _ ht htr => before_zero v (weight_nonneg m h) h₀ hrpos hz ht htr⟩

#print axioms first_zero_in_bracket

end CaputoBracket
