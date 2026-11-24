import Mathlib.Analysis.SpecificLimits.Normed

/-! # The signed remainder in the scalar error-function series -/

namespace CaputoErfBound

open scoped BigOperators

private noncomputable def magnitude (j : ℕ) (i : ℕ) : ℝ :=
  ((j : ℝ)^i / (i.factorial : ℝ)) / (2*(i : ℝ)+1)

/-- Scalar power series occurring after factoring `2 sqrt(j)/sqrt(pi)`. -/
noncomputable def scalarSeries (j : ℕ) : ℝ := ∑' i : ℕ, (-1 : ℝ)^i * magnitude j i

/-- Sum through index `count-1`, using exact rational coefficients. -/
def partialSum (j count : ℕ) : ℚ :=
  ∑ i ∈ Finset.range count, (-(j : ℚ))^i / ((i.factorial : ℚ)*(2*(i : ℚ)+1))

private theorem summable_magnitude (j : ℕ) : Summable (magnitude j) := by
  refine (Real.summable_pow_div_factorial (j : ℝ)).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ magnitude j i by unfold magnitude; positivity)]
  apply div_le_self (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem decreasing_tail {j : ℕ} (hj : j ≤ 5) :
    Antitone (fun i : ℕ => magnitude j (i+80)) := by
  apply antitone_nat_of_succ_le
  intro k
  let m := k+80
  change magnitude j (m+1) ≤ magnitude j m
  unfold magnitude
  apply div_le_div₀ (by positivity) _ (by positivity) (by push_cast; linarith)
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, ← div_mul_div_comm, Nat.cast_succ]
  apply mul_le_of_le_one_left (by positivity)
  apply (div_le_one (by positivity : (0:ℝ) < (m:ℝ)+1)).mpr
  exact_mod_cast (show j ≤ m+1 by dsimp [m]; omega)

private theorem cast_partial (j count : ℕ) :
    (partialSum j count : ℝ) = ∑ i ∈ Finset.range count, (-1 : ℝ)^i * magnitude j i := by
  unfold partialSum magnitude
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [show -(j : ℝ) = -1 * (j : ℝ) by simp, mul_pow]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- The scalar series lies between the two adjacent rational partial sums
used in the certificate. All five sample times have a decreasing tail
starting at the first omitted (even) index 80. -/
theorem five_sample_series_bounds {j : ℕ} (hj : j ≤ 5) :
    (partialSum j 80 : ℝ) ≤ scalarSeries j ∧ scalarSeries j ≤ (partialSum j 81 : ℝ) := by
  let t (i : ℕ) := magnitude j (i+80)
  let tail := ∑' i : ℕ, (-1 : ℝ)^i * t i
  have hs := summable_magnitude j
  have hts : Summable t := (summable_nat_add_iff 80).mpr hs
  have hd : Antitone t := decreasing_tail hj
  have hlow : 0 ≤ tail := by
    simpa [tail] using hd.alternating_series_le_tendsto hts.tendsto_alternating_series_tsum 0
  have hhigh : tail ≤ magnitude j 80 := by
    simpa [tail, t] using hd.tendsto_le_alternating_series hts.tendsto_alternating_series_tsum 0
  have hsplit : (partialSum j 80 : ℝ) + tail = scalarSeries j := by
    rw [cast_partial]
    have he : (-1:ℝ)^80 = 1 := by norm_num
    simpa [tail, t, scalarSeries, pow_add, he] using hs.alternating.sum_add_tsum_nat_add 80
  have hnext : (partialSum j 81 : ℝ) = (partialSum j 80 : ℝ) + magnitude j 80 := by
    rw [cast_partial, cast_partial, Finset.sum_range_succ]
    norm_num
  rw [← hsplit, hnext]
  exact ⟨le_add_of_nonneg_right hlow, add_le_add_right hhigh _⟩

#print axioms five_sample_series_bounds

end CaputoErfBound
