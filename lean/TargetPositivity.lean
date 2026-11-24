import HausdorffCriterion
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Polynomial

/-!
# Strict positivity for target moment matrices

Any finite positive measure on the closed unit interval with infinite support
evaluates each nonzero, interval-nonnegative polynomial to a strictly positive
integral. This applies to squares and to squares multiplied by x(1−x).
-/

open Polynomial Set MeasureTheory Matrix
open BoundaryRealization RivalExclusion IntervalCertificates

namespace TargetPositivity

noncomputable section

abbrev UnitInterval := Icc (0 : ℝ) 1

/-- Moments of a measure on the closed unit interval. -/
def moment (μ : Measure UnitInterval) (k : ℕ) : ℝ := ∫ x, (x : ℝ)^k ∂μ

private theorem integrable_cont (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {f : UnitInterval → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Evaluation of the algebraic moment functional equals integration. -/
theorem momentForm_integral (μ : Measure UnitInterval) [IsFiniteMeasure μ] (p : ℝ[X]) :
    momentForm (moment μ) p = ∫ x, p.eval (x : ℝ) ∂μ := by
  classical
  conv_lhs => rw [p.as_sum_support]
  conv_rhs => arg 2; ext x; rw [p.as_sum_support]
  simp only [map_sum, momentForm_monomial, eval_finsetSum, eval_monomial, moment]
  rw [integral_finsetSum _ (fun i _ => integrable_cont μ (by fun_prop))]
  simp only [integral_const_mul]

/-- Infinite support precludes concentration on the finite zero set of a
nonzero polynomial. Nonnegativity then gives a strictly positive integral. -/
theorem polynomial_strict (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {p : ℝ[X]} (hp : p ≠ 0)
    (hn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval x) : 0 < momentForm (moment μ) p := by
  rw [momentForm_integral]
  let f (x : UnitInterval) := p.eval (x : ℝ)
  have hc : Continuous f := p.continuous.comp continuous_subtype_val
  have hfin : {x : UnitInterval | p.IsRoot (x : ℝ)}.Finite :=
    (finite_setOf_isRoot hp).preimage Subtype.val_injective.injOn
  obtain ⟨x, hx, hne⟩ := hsupp.exists_notMem_finite hfin
  have hxne : f x ≠ 0 := hne
  apply (integral_pos_iff_support_of_nonneg (fun y : UnitInterval => hn y y.property)
    (integrable_cont μ hc)).mpr
  exact (Measure.mem_support_iff_forall x).mp hx _ <|
    (isOpen_ne_fun hc continuous_const).mem_nhds hxne

private theorem hankel_pos {d : ℕ → ℝ}
    (hsq : ∀ p : ℝ[X], p ≠ 0 → 0 < momentForm d (p^2)) (m : ℕ) :
    (hankel m d).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    simp [hankel, Nat.add_comm]
  · intro v hv
    cases m with
    | zero => exact False.elim (hv (Subsingleton.elim _ _))
    | succ n =>
      let p := ofFn (n+1) v
      have hp : p ≠ 0 := by
        intro he
        apply hv
        apply injective_ofFn (n+1)
        simpa [p] using he
      have hcoef (i : Fin (n+1)) : p.coeff i.val = v i :=
        ofFn_coeff_eq_val_of_lt _ i.isLt
      have h := hsq p hp
      rw [momentForm_square d p (Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos n) v))] at h
      simpa [hankelForm, hankel, dotProduct, mulVec, Finset.mul_sum, mul_assoc, hcoef] using h

/-- A finite positive target measure with infinite support has positive
definite Hankel and localizing matrices at every truncation order. -/
theorem target_matrices_posDef (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (hankel (n+1) (moment μ)).PosDef ∧ (localizing n (moment μ)).PosDef := by
  refine ⟨hankel_pos (fun p hp => polynomial_strict μ hsupp (pow_ne_zero 2 hp)
    (fun x _ => by simpa using sq_nonneg (p.eval x))) _, ?_⟩
  apply hankel_pos
  intro p hp
  rw [← HausdorffCriterion.momentForm_weighted]
  have hw : intervalWeight ≠ 0 := by
    apply mul_ne_zero X_ne_zero
    intro he
    have := congrArg (fun q : ℝ[X] => q.eval 0) he
    simp at this
  apply polynomial_strict μ hsupp (mul_ne_zero hw (pow_ne_zero 2 hp))
  intro x hx
  simp only [intervalWeight, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
  exact mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _)

#print axioms target_matrices_posDef

end
end TargetPositivity
