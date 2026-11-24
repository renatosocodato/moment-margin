import CaputoRational
import CaputoExpBound
import CaputoErfBound
import CaputoPiBound
import CaputoErfIdentity

/-!
# Five Caputo samples from the analytic enclosures

The square-root prefactor is enclosed by squaring rational bounds against
an interval for π. The exponential and scalar-series truncations are the
previously proved finite rational bounds. Their combined interval lies
inside each of the five printed fifteen-decimal enclosures.
-/

namespace CaputoMomentAssembly

open CaputoRational CaputoExpBound CaputoErfBound

private def scale : ℚ := 1000000000000000000000000
private def piLo : ℚ := 3141592653589793238462643 / scale
private def piHi : ℚ := 3141592653589793238462644 / scale

/-- Midpoint numerator for 2 sqrt(j)/sqrt(π), with a two-unit margin on either side. -/
private def factorNumerator : ℕ → ℕ
  | 1 => 1128379167095512573896158
  | 2 => 1595769121605730711759784
  | 3 => 1954410047611679686345538
  | 4 => 2256758334191025147792317
  | 5 => 2523132522020160048247149
  | _ => 0

private def factorLo (j : ℕ) : ℚ := ((factorNumerator j : ℚ) - 2) / scale
private def factorHi (j : ℕ) : ℚ := ((factorNumerator j : ℚ) + 2) / scale

/-- Series form of exp(j) erfc(sqrt(j)). -/
noncomputable def sample (j : ℕ) : ℝ :=
  Real.exp (j : ℝ) * (1 - 2 * Real.sqrt (j : ℝ) / Real.sqrt Real.pi * scalarSeries j)

noncomputable def samples : Five ℝ :=
  ⟨sample 1, sample 2, sample 3, sample 4, sample 5⟩

/-- Algebraic checks made in ℚ separately for each sample. -/
private def arithmetic (j N : ℕ) : Prop :=
  0 ≤ factorLo j ∧ 0 ≤ factorHi j ∧
  (factorLo j)^2 * piHi ≤ 4*j ∧ 4*j ≤ (factorHi j)^2 * piLo ∧
  0 ≤ partialSum j 80 ∧
  0 ≤ 1 - factorHi j * partialSum j 81 ∧
  (N : ℚ)/1000000000000000 ≤ expLower j * (1 - factorHi j * partialSum j 81) ∧
  expUpper j * (1 - factorLo j * partialSum j 80) ≤ (N+1 : ℕ)/1000000000000000

private theorem factor_bounds {j N : ℕ} (ha : arithmetic j N)
    (hpi : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ)) :
    (factorLo j : ℝ) ≤ 2 * Real.sqrt (j : ℝ) / Real.sqrt Real.pi ∧
      2 * Real.sqrt (j : ℝ) / Real.sqrt Real.pi ≤ (factorHi j : ℝ) := by
  let f := 2 * Real.sqrt (j : ℝ) / Real.sqrt Real.pi
  have hf : 0 ≤ f := by unfold f; positivity
  have hs : f^2 * Real.pi = 4*(j:ℝ) := by
    dsimp [f]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt Real.pi_pos.le,
      div_mul_cancel₀ _ Real.pi_pos.ne']
    ring
  have h₁ : (factorLo j : ℝ)^2 * (piHi : ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast ha.2.2.1
  have h₂ : 4*(j:ℝ) ≤ (factorHi j : ℝ)^2 * (piLo : ℝ) := by exact_mod_cast ha.2.2.2.1
  have hlo : 0 ≤ (factorLo j : ℝ) := by exact_mod_cast ha.1
  have hhi : 0 ≤ (factorHi j : ℝ) := by exact_mod_cast ha.2.1
  have low := (mul_le_mul_of_nonneg_left hpi.2 (sq_nonneg (factorLo j : ℝ))).trans h₁
  have high := h₂.trans (mul_le_mul_of_nonneg_left hpi.1 (sq_nonneg (factorHi j : ℝ)))
  rw [← hs] at low high
  exact ⟨(sq_le_sq₀ hlo hf).mp ((mul_le_mul_iff_left₀ Real.pi_pos).mp low),
    (sq_le_sq₀ hf hhi).mp ((mul_le_mul_iff_left₀ Real.pi_pos).mp high)⟩

private theorem enclose_sample (j N : ℕ) (hj : j ≤ 5) (ha : arithmetic j N)
    (hpi : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ)) : momentIn N (sample j) := by
  let f := 2 * Real.sqrt (j : ℝ) / Real.sqrt Real.pi
  obtain ⟨hfl, hfu⟩ := factor_bounds ha hpi
  obtain ⟨hsl, hsu⟩ := five_sample_series_bounds hj
  obtain ⟨hel, heu⟩ := five_sample_exp_bounds j hj
  obtain ⟨hl, hu, _, _, hs, hres, hlow, hupp⟩ := ha
  have hfl₀ : 0 ≤ (factorLo j : ℝ) := by exact_mod_cast hl
  have hfu₀ : 0 ≤ (factorHi j : ℝ) := by exact_mod_cast hu
  have hsl₀ : 0 ≤ (partialSum j 80 : ℝ) := by exact_mod_cast hs
  have hres₀ : 0 ≤ 1 - (factorHi j : ℝ) * (partialSum j 81 : ℝ) := by exact_mod_cast hres
  have hprodLo : (factorLo j : ℝ) * (partialSum j 80 : ℝ) ≤ f * scalarSeries j :=
    mul_le_mul hfl hsl hsl₀ (hfl₀.trans hfl)
  have hprodHi : f * scalarSeries j ≤ (factorHi j : ℝ) * (partialSum j 81 : ℝ) :=
    mul_le_mul hfu hsu (hsl₀.trans hsl) hfu₀
  have hresLo := sub_le_sub_left hprodHi 1
  have hresHi := sub_le_sub_left hprodLo 1
  have low := mul_le_mul hel hresLo hres₀ (Real.exp_pos _).le
  have high := mul_le_mul heu hresHi (hres₀.trans hresLo) ((Real.exp_pos _).le.trans heu)
  constructor
  · apply le_trans _ low
    exact_mod_cast hlow
  · apply high.trans
    exact_mod_cast hupp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The five analytic enclosures imply the rational input box of the certificate. -/
theorem moment_box_of_pi
    (hpi : (3141592653589793238462643 / 1000000000000000000000000 : ℝ) ≤ Real.pi ∧
      Real.pi ≤ (3141592653589793238462644 / 1000000000000000000000000 : ℝ)) :
    MomentBox samples := by
  have hp : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) := by
    simpa [piLo, piHi, scale] using hpi
  refine ⟨enclose_sample 1 _ (by decide) ?_ hp, enclose_sample 2 _ (by decide) ?_ hp,
    enclose_sample 3 _ (by decide) ?_ hp, enclose_sample 4 _ (by decide) ?_ hp,
    enclose_sample 5 _ (by decide) ?_ hp⟩
  all_goals unfold arithmetic; decide +kernel

/-- The five series values satisfy the printed moment box with no analytic hypotheses. -/
theorem moment_box : MomentBox samples := moment_box_of_pi CaputoPiBound.pi_decimal_24

/-- exp(j) erfc(sqrt(j)), with erfc defined from the Gaussian integral. -/
noncomputable def caputoSample (j : ℕ) : ℝ :=
  Real.exp (j : ℝ) * (1 - CaputoErfIdentity.erf (Real.sqrt (j : ℝ)))

theorem caputoSample_eq (j : ℕ) : caputoSample j = sample j := by
  simp only [caputoSample, sample, CaputoErfIdentity.erf_sqrt_nat]

/-- Every Caputo sample in the rational determinant certificate is enclosed. -/
theorem caputo_moment_box : MomentBox
    ⟨caputoSample 1, caputoSample 2, caputoSample 3, caputoSample 4, caputoSample 5⟩ := by
  simpa only [samples, caputoSample_eq] using moment_box

#print axioms caputo_moment_box

end CaputoMomentAssembly
