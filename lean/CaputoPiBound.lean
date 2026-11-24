import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact Machin enclosure for the half-order Caputo computation

The arctangent bounds use the first forty terms and the next partial sum,
as in the rational interval evaluator. All endpoints are defined over ℚ.
-/

open Finset Filter Real
open scoped Topology

namespace CaputoPiBound

/-- The first `n` terms of the arctangent series, computed in rational arithmetic. -/
def atanPartial (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, (-1)^i * x^(2*i+1) / ((2*i+1 : ℕ) : ℚ)

private theorem cast_partial (x : ℚ) (n : ℕ) :
    (atanPartial x n : ℝ) =
      ∑ i ∈ range n, (-1 : ℝ)^i * ((x : ℝ)^(2*i+1) / ((2*i+1 : ℕ) : ℝ)) := by
  simp [atanPartial, mul_div_assoc]

/-- For 0 ≤ x < 1, successive even and odd truncations enclose arctan x. -/
theorem atan_enclosure {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (atanPartial x (2*k) : ℝ) ≤ arctan x ∧ arctan x ≤ (atanPartial x (2*k+1) : ℝ) := by
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have h1 : (x : ℝ) < 1 := by exact_mod_cast hx1
  let f (i : ℕ) : ℝ := (x : ℝ) ^ (2*i+1) / ((2*i+1 : ℕ) : ℝ)
  have hm : Antitone f := by
    intro i j hij
    apply div_le_div₀ (pow_nonneg hx' _) (pow_le_pow_of_le_one hx' h1.le (by omega))
      (by positivity)
    exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ)^i * f i) atTop (𝓝 (arctan x)) := by
    have hs := Real.hasSum_arctan (x := (x : ℝ)) (by simpa only [Real.norm_eq_abs, abs_of_nonneg hx'] using h1)
    simpa only [f, mul_div_assoc] using hs.tendsto_sum_nat
  simp only [cast_partial]
  exact ⟨hm.alternating_series_le_tendsto ht k, hm.tendsto_le_alternating_series ht k⟩

/-- Lower endpoint of the Machin interval, choosing the upper endpoint
for the subtracted arctangent. -/
def piLower : ℚ := 16 * atanPartial (1/5) 40 - 4 * atanPartial (1/239) 41

/-- Upper endpoint of the Machin interval. -/
def piUpper : ℚ := 16 * atanPartial (1/5) 41 - 4 * atanPartial (1/239) 40

/-- The exact rational interval used by the evaluator contains π. -/
theorem machin_pi_enclosure : (piLower : ℝ) ≤ π ∧ π ≤ (piUpper : ℝ) := by
  have h5 := atan_enclosure (x := 1/5) (by norm_num) (by norm_num) 20
  have h239 := atan_enclosure (x := 1/239) (by norm_num) (by norm_num) 20
  norm_cast at h5 h239
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [piLower, piUpper, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div] at h5 h239
  constructor <;> linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
/-- The exact Machin interval lies inside this 24-decimal interval. -/
theorem pi_decimal_24 :
    (3141592653589793238462643 / 1000000000000000000000000 : ℝ) ≤ π ∧
    π ≤ (3141592653589793238462644 / 1000000000000000000000000 : ℝ) := by
  have hL : (3141592653589793238462643 / 1000000000000000000000000 : ℚ) ≤ piLower := by
    decide +kernel
  have hU : piUpper ≤ (3141592653589793238462644 / 1000000000000000000000000 : ℚ) := by
    decide +kernel
  exact ⟨le_trans (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hL) machin_pi_enclosure.1,
    le_trans machin_pi_enclosure.2 (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hU)⟩

#print axioms pi_decimal_24

#print axioms machin_pi_enclosure

end CaputoPiBound
