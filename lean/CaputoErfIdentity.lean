import CaputoErfBound
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integral identity for the error function at the Caputo sample times -/

namespace CaputoErfIdentity

open MeasureTheory Set
open scoped BigOperators

/-- The standard real error function, normalized by `2 / sqrt(pi)`. -/
noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t^2))

private noncomputable def term (j n : ℕ) (t : ℝ) : ℝ :=
  ((-(j : ℝ))^n / (n.factorial : ℝ)) * t^(2*n)

/-- Integrating the Taylor series on the fixed unit interval gives exactly
the scalar series bounded by the alternating remainder estimate. -/
theorem unit_integral_scalar (j : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (-(j : ℝ) * t^2)) = CaputoErfBound.scalarSeries j := by
  have hsum : HasSum (fun n => ∫ t in (0 : ℝ)..1, term j n t)
      (∫ t in (0 : ℝ)..1, Real.exp (-(j : ℝ) * t^2)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n (_ : ℝ) => (j : ℝ)^n / (n.factorial : ℝ))
    · intro n
      exact (continuous_const.mul (continuous_id.pow _)).aestronglyMeasurable
    · intro n
      apply Filter.Eventually.of_forall
      intro t ht
      have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := by simpa using ht
      have hpow := pow_le_one₀ ht'.1.le ht'.2 (n := 2*n)
      simp only [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        Nat.abs_cast, abs_of_nonneg ht'.1.le]
      exact mul_le_of_le_one_right (by positivity) hpow
    · exact Filter.Eventually.of_forall fun _ _ => Real.summable_pow_div_factorial _
    · exact intervalIntegrable_const
    · apply Filter.Eventually.of_forall
      intro t _
      rw [Real.exp_eq_exp_ℝ]
      have he (n : ℕ) : term j n t = (-(j:ℝ)*t^2)^n / (n.factorial:ℝ) := by
        simp only [term, mul_pow, pow_mul]
        ring
      simp_rw [he]
      exact NormedSpace.expSeries_div_hasSum_exp _
  rw [← hsum.tsum_eq]
  apply tsum_congr
  intro n
  change (∫ t in (0 : ℝ)..1, term j n t) =
    (-1:ℝ)^n * (((j:ℝ)^n / (n.factorial:ℝ)) / (2*(n:ℝ)+1))
  unfold term
  rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [show -(j:ℝ) = (-1:ℝ)*(j:ℝ) by simp, mul_pow]
  simp [div_eq_mul_inv, mul_assoc]

/-- The error-function integral and its series agree at the square root of
every nonnegative integer, including all five sample times. -/
theorem erf_sqrt_nat (j : ℕ) :
    erf (Real.sqrt (j : ℝ)) =
      (2*Real.sqrt (j : ℝ)/Real.sqrt Real.pi)*CaputoErfBound.scalarSeries j := by
  let a := Real.sqrt (j:ℝ)
  have ha : a^2 = (j:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hscale := intervalIntegral.mul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (f := fun t : ℝ => Real.exp (-(t^2))) a
  simp only [mul_zero, mul_one, mul_pow, ha] at hscale
  unfold erf
  change 2 / Real.sqrt Real.pi * (∫ t in (0 : ℝ)..a, Real.exp (-(t^2))) = _
  rw [← hscale]
  have heq : (∫ t in (0:ℝ)..1, Real.exp (-((j:ℝ)*t^2))) =
      CaputoErfBound.scalarSeries j := by simpa [neg_mul] using unit_integral_scalar j
  rw [heq]
  dsimp only [a]
  ring

/-- Applying the signed remainder gives lower and upper bounds for the
integral-defined error function at each sample time. -/
theorem five_sample_erf_bounds {j : ℕ} (hj : j ≤ 5) :
    let c := 2*Real.sqrt (j : ℝ)/Real.sqrt Real.pi
    c * (CaputoErfBound.partialSum j 80 : ℝ) ≤ erf (Real.sqrt (j : ℝ)) ∧
      erf (Real.sqrt (j : ℝ)) ≤ c * (CaputoErfBound.partialSum j 81 : ℝ) := by
  dsimp only
  rw [erf_sqrt_nat]
  have hc : 0 ≤ 2*Real.sqrt (j : ℝ)/Real.sqrt Real.pi := by positivity
  obtain ⟨hl, hu⟩ := CaputoErfBound.five_sample_series_bounds hj
  exact ⟨mul_le_mul_of_nonneg_left hl hc, mul_le_mul_of_nonneg_left hu hc⟩

#print axioms five_sample_erf_bounds
#print axioms unit_integral_scalar
#print axioms erf_sqrt_nat

end CaputoErfIdentity
