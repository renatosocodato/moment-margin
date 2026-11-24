import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The exponential Taylor enclosure used at the five Caputo sample times -/

namespace CaputoExpBound

open scoped BigOperators

/-- If the first omitted term has index `N`, the rest of the nonnegative
Taylor tail is dominated by a geometric series with ratio `x/(N+1)`. -/
theorem exp_taylor_enclosure (N : ℕ) (x : ℝ) (hx : 0 ≤ x) (hxN : x < (N : ℝ)+1) :
    let s := ∑ i ∈ Finset.range N, x^i / (i.factorial : ℝ)
    s ≤ Real.exp x ∧ Real.exp x ≤ s + (x^N / (N.factorial : ℝ)) / (1-x/((N : ℝ)+1)) := by
  dsimp only
  refine ⟨Real.sum_le_exp_of_nonneg hx _, ?_⟩
  let f (i : ℕ) := x^i / (i.factorial : ℝ)
  let r := x/((N : ℝ)+1)
  have hN : 0 < (N : ℝ)+1 := by positivity
  have hr : 0 ≤ r := div_nonneg hx hN.le
  have hr' : r < 1 := (div_lt_one hN).mpr hxN
  have hs : HasSum f (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have major (j : ℕ) : f (j+N) ≤ f N * r^j := by
    have hfac : (N.factorial : ℝ) * ((N : ℝ)+1)^j ≤ ((N+j).factorial : ℝ) := by
      exact_mod_cast (Nat.factorial_mul_pow_le_factorial (m := N) (n := j))
    have hden : 0 < (N.factorial : ℝ) * ((N : ℝ)+1)^j :=
      mul_pos (by exact_mod_cast N.factorial_pos) (pow_pos hN _)
    calc
      f (j+N) = x^(N+j) / ((N+j).factorial : ℝ) := by rw [Nat.add_comm]
      _ ≤ x^(N+j) / ((N.factorial : ℝ) * ((N : ℝ)+1)^j) :=
        div_le_div_of_nonneg_left (pow_nonneg hx _) hden hfac
      _ = f N * r^j := by simp [f, r, pow_add, div_pow, div_mul_div_comm]
  have hf := (summable_nat_add_iff N).mpr hs.summable
  have hg := (hasSum_geometric_of_lt_one hr hr').mul_left (f N)
  have htail := hf.tsum_le_tsum major hg.summable
  rw [hg.tsum_eq] at htail
  calc
    Real.exp x = (∑ i ∈ Finset.range N, f i) + ∑' j, f (j+N) := by
      rw [hs.summable.sum_add_tsum_nat_add, hs.tsum_eq]
    _ ≤ _ := by simpa only [f, r, div_eq_mul_inv] using
        add_le_add_right htail (∑ i ∈ Finset.range N, f i)

/-- Exact rational endpoints used by the implementation. Index 80 is
included and the first omitted index is 81. -/
def expLower (j : ℕ) : ℚ := ∑ i ∈ Finset.range 81, (j : ℚ)^i / (i.factorial : ℚ)

def expUpper (j : ℕ) : ℚ :=
  expLower j + ((j : ℚ)^81 / (Nat.factorial 81 : ℚ)) / (1-(j : ℚ)/82)

theorem five_sample_exp_bounds (j : ℕ) (hj : j ≤ 5) :
    (expLower j : ℝ) ≤ Real.exp (j : ℝ) ∧ Real.exp (j : ℝ) ≤ (expUpper j : ℝ) := by
  have h : (j : ℝ) ≤ 5 := by exact_mod_cast hj
  have hbound := exp_taylor_enclosure 81 (j : ℝ) (Nat.cast_nonneg j) (by norm_num; linarith)
  simp only [expUpper, expLower, Rat.cast_sum, Rat.cast_add, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]
  convert hbound using 1
  norm_num

#print axioms exp_taylor_enclosure
#print axioms five_sample_exp_bounds

end CaputoExpBound
