import HausdorffDual
import MarkovLukacs
import RivalExclusion
import BoundaryRealization
import AtomicAggregation

/-! Even truncated Hausdorff criterion with a finite atomic witness. -/

open Polynomial Matrix BigOperators Set
open RivalExclusion IntervalCertificates BoundaryRealization

namespace HausdorffCriterion

noncomputable section

private theorem weighted_monomial (i : ℕ) (a : ℝ) :
    intervalWeight * monomial i a = monomial (i+1) a - monomial (i+2) a := by
  simp only [intervalWeight, mul_sub, mul_one, sub_mul, ← C_mul_X_pow_eq_monomial,
    pow_succ]
  ring

theorem momentForm_weighted (d : ℕ → ℝ) (p : ℝ[X]) :
    momentForm d (intervalWeight * p) = momentForm (fun i => d (i+1)-d (i+2)) p := by
  have hsum : intervalWeight * p = ∑ i ∈ p.support, intervalWeight * monomial i (p.coeff i) := by
    conv_lhs => arg 2; rw [p.as_sum_support]
    rw [Finset.mul_sum]
  rw [hsum, map_sum]
  conv_rhs => rw [p.as_sum_support]
  simp only [map_sum, weighted_monomial, map_sub, momentForm_monomial, mul_sub]

private theorem square_nonneg {n : ℕ} (d : ℕ → ℝ) (p : ℝ[X])
    (hp : p.natDegree ≤ n) (h : (hankel (n+1) d).PosSemidef) :
    0 ≤ momentForm d (p^2) := by
  rw [momentForm_square d p hp]
  simpa [hankelForm, dotProduct, mulVec, hankel, Finset.mul_sum, mul_assoc] using
    h.dotProduct_mulVec_nonneg (fun i : Fin (n+1) => p.coeff i.val)

theorem polynomial_positive {n : ℕ} (d : ℕ → ℝ)
    (hH : (hankel (n+1) d).PosSemidef) (hK : (localizing n d).PosSemidef)
    (p : ℝ[X]) (hdeg : p.natDegree ≤ 2*n)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval x) : 0 ≤ momentForm d p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := MarkovLukacs.interval_nonneg_certificate p hdeg hp
  rw [map_add, momentForm_weighted]
  apply add_nonneg (square_nonneg d a ha hH)
  rcases hb with rfl | hb
  · simp
  · cases n with
    | zero => omega
    | succ m =>
      exact square_nonneg _ b (Nat.le_of_succ_le_succ hb) hK

/-- Finite atomic representation through order 2n; zero weights and repeated
nodes are allowed in this indexed version. -/
def Atomic {n : ℕ} (d : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∃ (w : Fin k → ℝ) (x : Fin k → Set.Icc (0 : ℝ) 1),
    (∀ i, 0 ≤ w i) ∧ ∀ j ≤ 2*n, d j = ∑ i, w i * (x i : ℝ)^j

/-- The two semidefinite matrices suffice, including when the constant
moment vanishes. -/
theorem hausdorff_sufficient {n : ℕ} (d : ℕ → ℝ)
    (hH : (hankel (n+1) d).PosSemidef) (hK : (localizing n d).PosSemidef) :
    Atomic (n:=n) d := by
  classical
  have h00 : 0 ≤ d 0 := by simpa [hankel] using hH.diag_nonneg (i := (0 : Fin (n+1)))
  by_cases hzero : d 0 = 0
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, by simp, ?_⟩
    intro j hj
    have hd : (X^j : ℝ[X]).natDegree ≤ 2*n := by simpa using hj
    have h₁ : (1+X^j : ℝ[X]).natDegree ≤ 2*n :=
      (natDegree_add_le _ _).trans (max_le (by simp) hd)
    have h₂ : (1-X^j : ℝ[X]).natDegree ≤ 2*n :=
      (natDegree_sub_le _ _).trans (max_le (by simp) hd)
    have hn₁ := polynomial_positive d hH hK _ h₁ (by
      intro x hx
      simp only [eval_add, eval_one, eval_pow, eval_X]
      exact add_nonneg zero_le_one (pow_nonneg hx.1 _))
    have hn₂ := polynomial_positive d hH hK _ h₂ (by
      intro x hx
      simpa using pow_le_one₀ hx.1 hx.2 (n:=j))
    have hm1 : momentForm d 1 = d 0 := by
      rw [show (1 : ℝ[X]) = monomial 0 1 by simp, momentForm_monomial, one_mul]
    have hmx : momentForm d (X^j) = d j := by
      rw [show (X^j : ℝ[X]) = monomial j 1 by rw [← C_mul_X_pow_eq_monomial, map_one, one_mul],
        momentForm_monomial, one_mul]
    simp only [map_add, map_sub, hm1, hmx, hzero] at hn₁ hn₂
    simpa using le_antisymm (sub_nonneg.mp hn₂) (by simpa using hn₁)
  · let y : HausdorffDual.Coordinates (2*n) := fun j => d j.val / d 0
    have hy0 : y 0 = 1 := by simp [y, hzero]
    have hy : HausdorffDual.PolynomialPositive y := by
      intro c hc
      let p : ℝ[X] := ofFn (2*n+1) c
      have hnd : p.natDegree ≤ 2*n :=
        Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) c)
      have hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval x := by
        intro x hx
        simpa [p, ofFn_eq_sum_monomial, eval_finsetSum, HausdorffDual.pairing,
          HausdorffDual.curve] using hc ⟨x,hx⟩
      have hnonneg := polynomial_positive d hH hK p hnd hp
      rw [momentForm_fin d p (ofFn_degree_lt c)] at hnonneg
      simp only [p, ofFn_coeff_eq_val_of_lt c (Fin.isLt _)] at hnonneg
      simpa [HausdorffDual.pairing, y, div_eq_mul_inv, Finset.sum_mul, mul_assoc] using
        div_nonneg hnonneg h00
    obtain ⟨k,w,x,hw,_,hrepr⟩ := HausdorffDual.finite_atomic_of_polynomialPositive y hy0 hy
    refine ⟨k, fun i => d 0 * w i, x, fun i => mul_nonneg h00 (hw i), ?_⟩
    intro j hj
    have hr := hrepr ⟨j, by omega⟩
    change (∑ i, w i * (x i : ℝ)^j) = d j / d 0 at hr
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hr]
    field_simp


private theorem atomic_hankel_psd (m : ℕ) (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) : (hankel m (atomicMoment S w)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [Matrix.conjTranspose_apply, hankel, Nat.add_comm]
  · intro v
    change 0 ≤ v ⬝ᵥ (hankel m (atomicMoment S w) *ᵥ v)
    rw [atomic_quadratic]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)

/-- The even truncated Hausdorff criterion, with distinct support nodes and
strictly positive masses. The zero sequence uses the empty support. -/
theorem hausdorff_iff {n : ℕ} (d : ℕ → ℝ) :
    (hankel (n+1) d).PosSemidef ∧ (localizing n d).PosSemidef ↔
      ∃ (S : Finset ℝ) (w : ℝ → ℝ), (∀ x ∈ S, 0 < w x) ∧
        (∀ x ∈ S, x ∈ Icc (0 : ℝ) 1) ∧ ∀ k ≤ 2*n, d k = atomicMoment S w k := by
  constructor
  · rintro ⟨hH,hK⟩
    obtain ⟨k,w,x,hw,hrepr⟩ := hausdorff_sufficient d hH hK
    obtain ⟨S,W,hW,hS,hm⟩ :=
      AtomicAggregation.aggregate_moments (fun i => (x i : ℝ)) w (fun i => (x i).property) hw
    exact ⟨S,W,hW,hS,fun j hj => (hrepr j hj).trans (hm j)⟩
  · rintro ⟨S,w,hw,hS,hm⟩
    have hH : hankel (n+1) d = hankel (n+1) (atomicMoment S w) := by
      ext i j
      exact hm _ (by have := i.isLt; have := j.isLt; omega)
    rw [hH, localizing_eq_atomic d S w hm]
    exact ⟨atomic_hankel_psd _ _ _ (fun x hx => (hw x hx).le),
      atomic_hankel_psd _ _ _ (fun x hx => mul_nonneg
        (mul_nonneg (hw x hx).le (hS x hx).1) (sub_nonneg.mpr (hS x hx).2))⟩

#print axioms polynomial_positive
#print axioms hausdorff_sufficient
#print axioms hausdorff_iff

end
end HausdorffCriterion
