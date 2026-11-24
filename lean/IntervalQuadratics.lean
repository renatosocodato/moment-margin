import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Irreducible quadratic factors in interval positivity certificates -/

namespace IntervalQuadratics

open Polynomial

/-- A monic irreducible quadratic over the reals is a translated square
plus a strictly positive square constant. -/
theorem irreducible_quadratic_square {p : ℝ[X]} (hm : p.Monic) (hi : Irreducible p)
    (hd : p.natDegree = 2) :
    ∃ a b : ℝ, 0 < b ∧ p = (X - C a)^2 + (C b)^2 := by
  have hc : p.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  have form : p = X^2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    calc
      p = _ := p.as_sum_range_C_mul_X_pow
      _ = _ := by rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                  simp [hc, add_comm, add_left_comm]
  let a := -p.coeff 1 / 2
  let d := p.coeff 0 - a^2
  have hval (x : ℝ) : p.eval x = (x-a)^2 + d := by
    conv_lhs => rw [form]
    simp [a, d]
    ring
  have hpos : 0 < d := by
    by_contra! hnonpos
    have hroot : p.IsRoot (a+Real.sqrt (-d)) := by
      change p.eval _ = 0
      rw [hval, add_sub_cancel_left, Real.sq_sqrt (neg_nonneg.mpr hnonpos), neg_add_cancel]
    exact hi.not_isRoot_of_natDegree_ne_one (by omega) hroot
  refine ⟨a, Real.sqrt d, Real.sqrt_pos.mpr hpos, Polynomial.funext fun x => ?_⟩
  simp [hval, Real.sq_sqrt hpos.le]

/-- Consequently an irreducible monic quadratic is strictly positive on all
of the real line. -/
theorem irreducible_quadratic_eval_pos {p : ℝ[X]} (hm : p.Monic) (hi : Irreducible p)
    (hd : p.natDegree = 2) (x : ℝ) : 0 < p.eval x := by
  obtain ⟨a, b, hb, hp⟩ := irreducible_quadratic_square hm hi hd
  rw [hp]
  simpa using add_pos_of_nonneg_of_pos (sq_nonneg (x-a)) (pow_pos hb 2)


/-- Degree-sharp interval certificate. The linear square takes opposite
signed square roots of the quadratic at the two endpoints. -/
theorem irreducible_quadratic_interval_square {p : ℝ[X]} (hm : p.Monic)
    (hi : Irreducible p) (hd : p.natDegree = 2) :
    ∃ (s : ℝ[X]) (t : ℝ), s.natDegree ≤ 1 ∧
      p = s^2 + X*(1-X)*(C t)^2 := by
  obtain ⟨a, b, _, hp⟩ := irreducible_quadratic_square hm hi hd
  let u := Real.sqrt (a^2+b^2)
  let v := Real.sqrt ((1-a)^2+b^2)
  have hu : u^2 = a^2+b^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hv : v^2 = (1-a)^2+b^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hau : a ≤ u := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hav : 1-a ≤ v := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have huv : 1 ≤ u+v := by linarith
  let t := Real.sqrt ((u+v)^2-1)
  have ht : t^2 = (u+v)^2-1 := Real.sq_sqrt (by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) huv])
  refine ⟨C u - C (u+v)*X, t, ?_, ?_⟩
  · apply (natDegree_sub_le _ _).trans
    apply max_le (by simp)
    simpa using (natDegree_mul_le (p := C (u+v)) (q := (X : ℝ[X])))
  · apply Polynomial.funext
    intro x
    rw [hp]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_mul, eval_one, ht]
    linear_combination (x-1)*hu - x*hv

#print axioms irreducible_quadratic_square
#print axioms irreducible_quadratic_eval_pos
#print axioms irreducible_quadratic_interval_square

end IntervalQuadratics
