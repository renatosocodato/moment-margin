import AlternatingCorner
import Mathlib.Tactic.FinCases

/-!
# Manuscript statement and boundary checks

This file expresses the fixed-endpoint box directly in the paper's reading
coordinates, without using the implementation's endpoint or corner definitions
in the statement being checked.
-/

open Polynomial BigOperators AlternatingCorner

namespace ManuscriptAudit

noncomputable section

def reading {m : ℕ} (left right : ℝ) (z : Fin m → ℝ) (j : Fin (m + 2)) : ℝ :=
  if hj : j.val = 0 then left
  else if ht : j.val = m + 1 then right
  else z ⟨j.val - 1, by omega⟩

def paperCorner {m : ℕ} (u : Fin m → ℝ) (r : ℝ) (k : Fin m) : ℝ :=
  if Even (k.val + 1) then u k + r else u k - r

def paperFunctional (nodes : List ℝ) (left right : ℝ)
    (z : Fin (2 * nodes.length) → ℝ) : ℝ :=
  ∑ i : Fin (2 * nodes.length + 1),
    (((nodes ++ nodes).map fun a => (X : ℝ[X]) - C a).prod).coeff i.val *
      (reading left right z i.succ - reading left right z i.castSucc)

private theorem reading_agrees {m : ℕ} (left right : ℝ) (z : Fin m → ℝ) :
    reading left right z = withEndpoints left right z := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [reading, withEndpoints]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [reading, withEndpoints]
    · have h : k.val ≠ m := Nat.ne_of_lt k.isLt
      simp [reading, withEndpoints, h]

private theorem corner_agrees {m : ℕ} (u : Fin m → ℝ) (r : ℝ) :
    paperCorner u r = corner u r := by
  funext k
  by_cases h : Even (k.val + 1)
  · simp [paperCorner, corner, h, h.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp h
    simp [paperCorner, corner, h, ho.neg_one_pow, sub_eq_add_neg]

private theorem functional_agrees (nodes : List ℝ) (left right : ℝ)
    (z : Fin (2 * nodes.length) → ℝ) :
    paperFunctional nodes left right z =
      incrementFunctional (squareCoeffs nodes) (withEndpoints left right z) := by
  simp only [paperFunctional, List.map_append, List.prod_append, reading_agrees,
    incrementFunctional, squareCoeffs, nodePolynomial, pow_two]

/-- Manuscript specification, including feasibility and the equality condition. -/
theorem alternating_corner_spec (nodes : List ℝ) (hn : ∀ a ∈ nodes, 0 ≤ a)
    (u z : Fin (2 * nodes.length) → ℝ) (r left right : ℝ) (hr : 0 ≤ r)
    (hz : ∀ j, |z j - u j| ≤ r) :
    (∀ j, |paperCorner u r j - u j| ≤ r) ∧
    paperFunctional nodes left right (paperCorner u r) ≤ paperFunctional nodes left right z ∧
    ((∀ a ∈ nodes, 0 < a) →
      paperFunctional nodes left right (paperCorner u r) = paperFunctional nodes left right z →
      z = paperCorner u r) := by
  simp only [corner_agrees, functional_agrees]
  obtain ⟨hmem, hmin⟩ := node_corner_minimizes nodes hn u z r left right hr hz
  exact ⟨hmem, hmin, fun hp heq => node_corner_unique nodes hp u z r left right hz heq⟩

private def centre : Fin 2 → ℝ := fun j => if j.val = 0 then 1/3 else 2/3
private def alternative : Fin 2 → ℝ := fun j => if j.val = 0 then 1/3 else 3/4

private theorem zero_value (z : Fin 2 → ℝ) : paperFunctional [0] 0 1 z = 1 - z 1 := by
  rw [functional_agrees]
  unfold incrementFunctional
  simp only [squareCoeffs, nodePolynomial, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, map_zero, sub_zero, mul_one]
  change (∑ i : Fin 3, (X^2 : ℝ[X]).coeff i.val *
    (withEndpoints 0 1 z i.succ - withEndpoints 0 1 z i.castSucc)) = _
  norm_num [Fin.sum_univ_succ, coeff_X_pow, withEndpoints]
  exact Fin.snoc_last (α := fun _ : Fin 3 => ℝ) 1 z

/-- With one zero node and positive radius, two distinct admissible readings tie. -/
theorem zero_node_nonuniqueness :
    (∀ j, |alternative j - centre j| ≤ (1/12 : ℝ)) ∧
    alternative ≠ paperCorner centre (1/12) ∧
    paperFunctional [0] 0 1 alternative =
      paperFunctional [0] 0 1 (paperCorner centre (1/12)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [alternative, centre]
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num [alternative, centre, paperCorner] at h0
  · rw [zero_value, zero_value]
    norm_num [alternative, centre, paperCorner, Fin.val_one]


private def reversed : Fin 2 → ℝ := fun j => if j.val = 0 then 5/12 else 7/12

/-- Swapping the lower and upper choices can give a strictly worse value. -/
theorem reverse_parity_fails :
    (∀ j, |reversed j - centre j| ≤ (1/12 : ℝ)) ∧
    paperFunctional [0] 0 1 (paperCorner centre (1/12)) <
      paperFunctional [0] 0 1 reversed := by
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [reversed, centre]
  · rw [zero_value, zero_value]
    norm_num [reversed, centre, paperCorner, Fin.val_one]

#print axioms alternating_corner_spec
#print axioms zero_node_nonuniqueness
#print axioms reverse_parity_fails

end

end ManuscriptAudit
