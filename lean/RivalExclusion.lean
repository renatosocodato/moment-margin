import AlternatingCorner
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic

/-! Uniform-grid exclusion of finite atomic rival increment vectors. -/

open Polynomial BigOperators AlternatingCorner

namespace RivalExclusion

noncomputable section

def increment {n : ℕ} (z : Fin (2 * n + 2) → ℝ) (i : ℕ) : ℝ :=
  if hi : i < 2 * n + 1 then
    z (Fin.succ ⟨i, hi⟩) - z (Fin.castSucc ⟨i, hi⟩)
  else 0

/-- Evaluate a polynomial against a sequence of moments. -/
def momentForm (d : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun i => d i • LinearMap.id

@[simp] theorem momentForm_monomial (d : ℕ → ℝ) (i : ℕ) (a : ℝ) :
    momentForm d (monomial i a) = a * d i := by
  simp [momentForm, Polynomial.sum_monomial_index, smul_eq_mul, mul_comm]

theorem momentForm_fin (d : ℕ → ℝ) (p : ℝ[X]) {N : ℕ} (h : p.degree < N) :
    momentForm d p = ∑ i : Fin N, p.coeff i.val * d i.val := by
  change p.sum (fun i a => d i * a) = _
  rw [← Polynomial.sum_fin (fun i a => d i * a) (by simp) h]
  simp only [mul_comm]

/-- Hankel quadratic form in coefficient coordinates. -/
def hankelForm {n : ℕ} (d : ℕ → ℝ) (a : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * d (i.val + j.val) * a j

theorem momentForm_square (d : ℕ → ℝ) (p : ℝ[X]) {n : ℕ}
    (h : p.natDegree ≤ n) :
    momentForm d (p^2) = hankelForm d (fun i : Fin (n + 1) => p.coeff i.val) := by
  have hp : p = ∑ i : Fin (n+1), monomial i.val (p.coeff i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => monomial k (p.coeff k))]
    exact p.as_sum_range' _ (Nat.lt_succ_of_le h)
  unfold hankelForm
  conv_lhs => rw [hp, pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, monomial_mul_monomial,
    momentForm_monomial]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring_nf

theorem nodePolynomial_monic_degree (nodes : List ℝ) :
    (nodePolynomial nodes).Monic ∧ (nodePolynomial nodes).natDegree = nodes.length := by
  induction nodes with
  | nil => simp [nodePolynomial, monic_one]
  | cons x xs ih =>
    change ((X - C x) * nodePolynomial xs).Monic ∧
      ((X - C x) * nodePolynomial xs).natDegree = xs.length + 1
    have hx : (X - C x).Monic := monic_X_sub_C x
    refine ⟨hx.mul ih.1, ?_⟩
    rw [Polynomial.natDegree_mul hx.ne_zero ih.1.ne_zero, natDegree_X_sub_C, ih.2, Nat.add_comm]

theorem nodePolynomial_eval_zero {nodes : List ℝ} {x : ℝ} (hx : x ∈ nodes) :
    (nodePolynomial nodes).eval x = 0 := by
  induction nodes with
  | nil => simp at hx
  | cons a nodes ih =>
    change ((X - C a) * nodePolynomial nodes).eval x = 0
    rw [eval_mul]
    rcases List.mem_cons.mp hx with h | h
    · simp [h]
    · rw [ih h, mul_zero]

/-- A finite atomic moment functional evaluates a polynomial at the atoms. -/
theorem momentForm_atoms {ι : Type*} [Fintype ι] (w x : ι → ℝ) (p : ℝ[X]) :
    momentForm (fun k => ∑ i, w i * x i ^ k) p = ∑ i, w i * p.eval (x i) := by
  classical
  conv_lhs => rw [p.as_sum_support]
  simp only [map_sum, momentForm_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [p.as_sum_support]
  simp only [eval_finsetSum, eval_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem node_functional_eq_hankel (nodes : List ℝ) (z : Fin (2 * nodes.length + 2) → ℝ) :
    incrementFunctional (squareCoeffs nodes) z =
      hankelForm (increment z) (fun i : Fin (nodes.length + 1) =>
        (nodePolynomial nodes).coeff i.val) := by
  obtain ⟨hm, hd⟩ := nodePolynomial_monic_degree nodes
  have hb : (nodePolynomial nodes ^ 2).degree < (2 * nodes.length + 1 : ℕ) := by
    rw [degree_eq_natDegree (hm.pow 2).ne_zero, hm.natDegree_pow, hd]
    exact_mod_cast Nat.lt_succ_self (2 * nodes.length)
  rw [← momentForm_square _ _ hd.le, momentForm_fin _ _ hb]
  exact Finset.sum_congr rfl fun i _ => by simp [squareCoeffs, increment, i.isLt]

/-- Positive definiteness at the corner excludes every such rival in the
fixed-endpoint reading box. The node list permits padding. -/
theorem excludes_rival (nodes : List ℝ) (hn : ∀ a ∈ nodes, 0 ≤ a)
    (u v : Fin (2 * nodes.length) → ℝ) (left right r : ℝ)
    (hr : 0 ≤ r) (hv : ∀ i, |v i - u i| ≤ r)
    {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hx : ∀ i, x i ∈ nodes)
    (hmom : ∀ k < 2 * nodes.length + 1,
      increment (withEndpoints left right v) k = ∑ i, w i * x i ^ k)
    (hpd : ∀ a : Fin (nodes.length + 1) → ℝ, a ≠ 0 →
      0 < hankelForm (increment (withEndpoints left right (corner u r))) a) : False := by
  obtain ⟨hm, hd⟩ := nodePolynomial_monic_degree nodes
  let a : Fin (nodes.length + 1) → ℝ := fun i => (nodePolynomial nodes).coeff i.val
  have ha : a ≠ 0 := by
    intro heq
    have hone : a (Fin.last nodes.length) = 1 := by
      change (nodePolynomial nodes).coeff nodes.length = 1
      rw [← hd]
      exact hm
    rw [heq] at hone
    norm_num at hone
  have hb : (nodePolynomial nodes ^ 2).degree < (2 * nodes.length + 1 : ℕ) := by
    rw [degree_eq_natDegree (hm.pow 2).ne_zero, hm.natDegree_pow, hd]
    exact_mod_cast Nat.lt_succ_self (2 * nodes.length)
  have hz : incrementFunctional (squareCoeffs nodes) (withEndpoints left right v) = 0 := by
    calc
      _ = momentForm (increment (withEndpoints left right v)) (nodePolynomial nodes ^ 2) := by
        rw [momentForm_fin _ _ hb]
        exact Finset.sum_congr rfl fun i _ => by simp [squareCoeffs, increment, i.isLt]
      _ = momentForm (fun k => ∑ i, w i * x i ^ k) (nodePolynomial nodes ^ 2) := by
        rw [momentForm_fin _ _ hb, momentForm_fin _ _ hb]
        exact Finset.sum_congr rfl fun i _ => by rw [hmom i.val i.isLt]
      _ = 0 := by
        rw [momentForm_atoms]
        simp [eval_pow, nodePolynomial_eval_zero (hx _)]
  have hle := (node_corner_minimizes nodes hn u v r left right hr hv).2
  rw [node_functional_eq_hankel, hz] at hle
  exact (not_lt_of_ge hle) (hpd a ha)

#print axioms node_functional_eq_hankel
#print axioms excludes_rival

end

end RivalExclusion
