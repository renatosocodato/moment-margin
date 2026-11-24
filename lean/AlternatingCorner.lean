import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The alternating corner of the reading box

This file checks the algebraic and finite-dimensional optimization steps in
Section 3 of "Exact sampling thresholds and separation margins in
peak-normalized fractional relaxation". The endpoints, radius, and sign
conventions agree with the reading coordinates in the paper.
-/

open Polynomial BigOperators

namespace AlternatingCorner

noncomputable section

/-- The node polynomial; duplicate entries and zero nodes are allowed. -/
def nodePolynomial (nodes : List ℝ) : ℝ[X] :=
  (nodes.map fun a => X - C a).prod

private def signedCoeff (nodes : List ℝ) (k : ℕ) : ℝ :=
  (-1) ^ (nodes.length + k) * (nodePolynomial nodes).coeff k

private theorem signedCoeff_zero (a : ℝ) (nodes : List ℝ) :
    signedCoeff (a :: nodes) 0 = a * signedCoeff nodes 0 := by
  simp [signedCoeff, nodePolynomial, pow_succ, sub_mul]
  ring

private theorem signedCoeff_succ (a : ℝ) (nodes : List ℝ) (k : ℕ) :
    signedCoeff (a :: nodes) (k + 1) =
      signedCoeff nodes k + a * signedCoeff nodes (k + 1) := by
  have hs : nodes.length + 1 + (k + 1) = nodes.length + k + 2 := by omega
  have ht : nodes.length + (k + 1) = nodes.length + k + 1 := by omega
  simp only [signedCoeff, nodePolynomial, List.length_cons, List.map_cons, List.prod_cons,
    sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, hs, ht, pow_succ]
  ring

private theorem signedCoeff_nonneg (nodes : List ℝ)
    (hn : ∀ a ∈ nodes, 0 ≤ a) (k : ℕ) : 0 ≤ signedCoeff nodes k := by
  induction nodes generalizing k with
  | nil =>
    cases k with
    | zero => simp [signedCoeff, nodePolynomial]
    | succ k => simp [signedCoeff, nodePolynomial, coeff_one]
  | cons a nodes ih =>
    have ha := hn a (by simp)
    have ht : ∀ x ∈ nodes, 0 ≤ x := fun x hx => hn x (by simp [hx])
    cases k with
    | zero => rw [signedCoeff_zero]; exact mul_nonneg ha (ih ht 0)
    | succ k =>
      rw [signedCoeff_succ]
      exact add_nonneg (ih ht k) (mul_nonneg ha (ih ht (k + 1)))

private theorem signedCoeff_pos (nodes : List ℝ)
    (hn : ∀ a ∈ nodes, 0 < a) (k : ℕ) (hk : k ≤ nodes.length) :
    0 < signedCoeff nodes k := by
  induction nodes generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    simp [signedCoeff, nodePolynomial]
  | cons a nodes ih =>
    have ha := hn a (by simp)
    have ht : ∀ x ∈ nodes, 0 < x := fun x hx => hn x (by simp [hx])
    cases k with
    | zero => rw [signedCoeff_zero]; exact mul_pos ha (ih ht 0 (Nat.zero_le _))
    | succ k =>
      rw [signedCoeff_succ]
      apply add_pos_of_pos_of_nonneg (ih ht k (by simpa using hk))
      exact mul_nonneg ha.le (signedCoeff_nonneg nodes (fun x hx => (ht x hx).le) _)

private theorem signedCoeff_append_self (nodes : List ℝ) (k : ℕ) :
    signedCoeff (nodes ++ nodes) k = (-1) ^ k * ((nodePolynomial nodes)^2).coeff k := by
  have h : (-1 : ℝ) ^ (nodes.length + nodes.length) = 1 :=
    Even.neg_one_pow ⟨nodes.length, rfl⟩
  unfold signedCoeff nodePolynomial
  rw [List.length_append, List.map_append, List.prod_append, ← pow_two, pow_add, h, one_mul]

/-- Squared node coefficients alternate weakly, including zero nodes. -/
theorem square_coeff_alternates (nodes : List ℝ)
    (hn : ∀ a ∈ nodes, 0 ≤ a) (k : ℕ) :
    0 ≤ (-1) ^ k * ((nodePolynomial nodes)^2).coeff k := by
  rw [← signedCoeff_append_self]
  exact signedCoeff_nonneg _ (by simpa) _

/-- Strict alternation holds through the degree if all roots are positive. -/
theorem square_coeff_strictly_alternates (nodes : List ℝ)
    (hn : ∀ a ∈ nodes, 0 < a) (k : ℕ) (hk : k ≤ 2 * nodes.length) :
    0 < (-1) ^ k * ((nodePolynomial nodes)^2).coeff k := by
  rw [← signedCoeff_append_self]
  apply signedCoeff_pos _ (by simpa)
  simpa [two_mul] using hk

/-- Index k is the reading j = k + 1 of the manuscript. -/
def corner {m : ℕ} (u : Fin m → ℝ) (r : ℝ) (k : Fin m) : ℝ :=
  u k + (-1 : ℝ) ^ (k.val + 1) * r

private theorem sign_cases (k : ℕ) : (-1 : ℝ)^k = 1 ∨ (-1 : ℝ)^k = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h, one_mul]
    · left; rw [pow_succ, h]; norm_num

private theorem corner_mem {m : ℕ} (u : Fin m → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ∀ k, |corner u r k - u k| ≤ r := by
  intro k
  rcases sign_cases (k.val + 1) with h | h <;> simp [corner, h, abs_of_nonneg hr]

private theorem term_le {m : ℕ} (u z : Fin m → ℝ) (r : ℝ) (d : Fin m → ℝ)
    (hd : ∀ k, 0 ≤ (-1)^k.val * d k) (hz : ∀ k, |z k - u k| ≤ r)
    (k : Fin m) : d k * corner u r k ≤ d k * z k := by
  rcases sign_cases k.val with h | h
  · have hsign : 0 ≤ d k := by simpa [h] using hd k
    apply mul_le_mul_of_nonneg_left _ hsign
    have hlow := (abs_le.mp (hz k)).1
    simp only [corner, pow_succ, h, one_mul]
    linarith
  · have hsign : d k ≤ 0 := by simpa [h] using hd k
    apply mul_le_mul_of_nonpos_left _ hsign
    have hhigh := (abs_le.mp (hz k)).2
    simp only [corner, pow_succ, h, neg_mul, one_mul, neg_neg]
    linarith

/-- The alternating corner is a minimizer of the linear form on the box. -/
theorem corner_minimizes {m : ℕ} (u z : Fin m → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (d : Fin m → ℝ) (hd : ∀ k, 0 ≤ (-1)^k.val * d k)
    (hz : ∀ k, |z k - u k| ≤ r) :
    (∀ k, |corner u r k - u k| ≤ r) ∧
      (∑ k, d k * corner u r k) ≤ ∑ k, d k * z k :=
  ⟨corner_mem u r hr, Finset.sum_le_sum fun k _ => term_le u z r d hd hz k⟩

/-- With strict signs, any point attaining the corner's value is the corner. -/
theorem corner_unique {m : ℕ} (u z : Fin m → ℝ) (r : ℝ) (d : Fin m → ℝ)
    (hd : ∀ k, 0 < (-1)^k.val * d k) (hz : ∀ k, |z k - u k| ≤ r)
    (heq : (∑ k, d k * corner u r k) = ∑ k, d k * z k) :
    z = corner u r := by
  have ht := (Finset.sum_eq_sum_iff_of_le
    (fun k _ => term_le u z r d (fun i => (hd i).le) hz k)).mp heq
  funext k
  have hne : d k ≠ 0 := by
    intro h
    simpa [h] using hd k
  exact (mul_left_cancel₀ hne (ht k (Finset.mem_univ k))).symm

/-- Reinsert the fixed first and last readings. -/
def withEndpoints {m : ℕ} (first last : ℝ) (z : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons first (Fin.snoc z last)

/-- The functional in Section 3, written in increments. -/
def incrementFunctional {m : ℕ} (c : Fin (m + 1) → ℝ) (z : Fin (m + 2) → ℝ) : ℝ :=
  ∑ i, c i * (z i.succ - z i.castSucc)

/-- The slope at free reading k + 1 is the difference of adjacent coefficients. -/
def readingSlope {m : ℕ} (c : Fin (m + 1) → ℝ) (k : Fin m) : ℝ :=
  c k.castSucc - c k.succ

/-- Summing by parts gives the free reading slopes and the endpoint constant. -/
theorem increment_eq_reading_form {m : ℕ} (c : Fin (m + 1) → ℝ)
    (first last : ℝ) (z : Fin m → ℝ) :
    incrementFunctional c (withEndpoints first last z) =
      (∑ k, readingSlope c k * z k) + (c (Fin.last m) * last - c 0 * first) := by
  let y := withEndpoints first last z
  have hy_mid (k : Fin m) : y k.castSucc.succ = z k := by
    simp [y, withEndpoints]
  have hy_mid' (k : Fin m) : y k.succ.castSucc = z k := by
    have h : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
    rw [h]
    exact hy_mid k
  have hy_left : y (0 : Fin (m + 1)).castSucc = first := by
    simp [y, withEndpoints]
  have hy_right : y (Fin.last m).succ = last := by
    simp [y, withEndpoints]
  have ha :
      (∑ i : Fin (m + 1), c i * y i.succ) =
        (∑ k : Fin m, c k.castSucc * z k) + c (Fin.last m) * last := by
    rw [Fin.sum_univ_castSucc]
    simp only [hy_mid, hy_right]
  have hb :
      (∑ i : Fin (m + 1), c i * y i.castSucc) =
        c 0 * first + ∑ k : Fin m, c k.succ * z k := by
    rw [Fin.sum_univ_succ]
    simp only [hy_left, hy_mid']
  change (∑ i : Fin (m + 1), c i * (y i.succ - y i.castSucc)) = _
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ha, hb]
  simp_rw [readingSlope, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem signed_slope {m : ℕ} (c : Fin (m + 1) → ℝ) (k : Fin m) :
    (-1)^k.val * readingSlope c k =
      (-1)^k.castSucc.val * c k.castSucc + (-1)^k.succ.val * c k.succ := by
  simp only [readingSlope, Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

/-- Coefficients of the squared node polynomial, indexed from zero to its degree. -/
def squareCoeffs (nodes : List ℝ) (i : Fin (2 * nodes.length + 1)) : ℝ :=
  ((nodePolynomial nodes)^2).coeff i.val

/-- The alternating corner minimizes the increment functional for every nonnegative node list. -/
theorem node_corner_minimizes (nodes : List ℝ) (hn : ∀ a ∈ nodes, 0 ≤ a)
    (u z : Fin (2 * nodes.length) → ℝ) (r first last : ℝ) (hr : 0 ≤ r)
    (hz : ∀ k, |z k - u k| ≤ r) :
    (∀ k, |corner u r k - u k| ≤ r) ∧
      incrementFunctional (squareCoeffs nodes) (withEndpoints first last (corner u r)) ≤
        incrementFunctional (squareCoeffs nodes) (withEndpoints first last z) := by
  have hd : ∀ k, 0 ≤ (-1)^k.val * readingSlope (squareCoeffs nodes) k := by
    intro k
    rw [signed_slope]
    exact add_nonneg (square_coeff_alternates nodes hn k.castSucc.val)
      (square_coeff_alternates nodes hn k.succ.val)
  obtain ⟨hm, hle⟩ := corner_minimizes u z r hr _ hd hz
  refine ⟨hm, ?_⟩
  rw [increment_eq_reading_form, increment_eq_reading_form]
  exact add_le_add hle le_rfl

/-- For positive nodes, equality forces all free readings to equal the corner. -/
theorem node_corner_unique (nodes : List ℝ) (hn : ∀ a ∈ nodes, 0 < a)
    (u z : Fin (2 * nodes.length) → ℝ) (r first last : ℝ)
    (hz : ∀ k, |z k - u k| ≤ r)
    (heq : incrementFunctional (squareCoeffs nodes) (withEndpoints first last (corner u r)) =
      incrementFunctional (squareCoeffs nodes) (withEndpoints first last z)) :
    z = corner u r := by
  have hd : ∀ k, 0 < (-1)^k.val * readingSlope (squareCoeffs nodes) k := by
    intro k
    rw [signed_slope]
    apply add_pos (square_coeff_strictly_alternates nodes hn k.castSucc.val _)
      (square_coeff_strictly_alternates nodes hn k.succ.val _)
    all_goals exact Nat.le_of_lt_succ (Fin.isLt _)
  rw [increment_eq_reading_form, increment_eq_reading_form] at heq
  exact corner_unique u z r _ hd hz (add_right_cancel heq)


#print axioms square_coeff_alternates
#print axioms square_coeff_strictly_alternates
#print axioms increment_eq_reading_form
#print axioms node_corner_minimizes
#print axioms node_corner_unique

end

end AlternatingCorner
