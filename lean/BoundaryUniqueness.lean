import RivalExclusion
import BoundaryRealization

/-!
# Uniqueness of the boundary reading among atomic rivals

The rival's own node polynomial tests the corner measure. Equality in the
closed box forces that polynomial to vanish at every positive-mass corner
atom. Since the corner already has n distinct atoms, the rival's n listed
roots must be precisely those interior nodes, even if its original list
allowed repeats or endpoint roots.
-/

open Polynomial BigOperators AlternatingCorner RivalExclusion BoundaryRealization

namespace BoundaryUniqueness

noncomputable section

/-- Evaluation of the squared node test using only the truncated moments. -/
theorem node_test_atomic {ι : Type*} (nodes : List ℝ) (z : Fin (2*nodes.length+2) → ℝ)
    (T : Finset ι) (w x : ι → ℝ)
    (hm : ∀ k ≤ 2*nodes.length, increment z k = ∑ i ∈ T, w i * (x i)^k) :
    incrementFunctional (squareCoeffs nodes) z =
      ∑ i ∈ T, w i * ((nodePolynomial nodes).eval (x i))^2 := by
  classical
  obtain ⟨hmon, hdeg⟩ := nodePolynomial_monic_degree nodes
  have hd : (nodePolynomial nodes ^ 2).natDegree < 2*nodes.length+1 := by
    rw [hmon.natDegree_pow, hdeg]
    omega
  let P := nodePolynomial nodes ^ 2
  have heval (y : ℝ) : P.eval y =
      ∑ j : Fin (2*nodes.length+1), P.coeff j.val * y^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => P.coeff k * y^k)]
    exact eval_eq_sum_range' hd y
  calc
    _ = ∑ j : Fin (2*nodes.length+1), P.coeff j.val * increment z j.val :=
      Finset.sum_congr rfl fun i _ => by simp [squareCoeffs, increment, i.isLt, P]
    _ = ∑ j : Fin (2*nodes.length+1), ∑ i ∈ T, w i * (P.coeff j.val * (x i)^j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hm j.val (Nat.le_of_lt_succ j.isLt), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, ← heval]
      simp [P]

private theorem eval_zero_iff_mem (nodes : List ℝ) (x : ℝ) :
    (nodePolynomial nodes).eval x = 0 ↔ x ∈ nodes := by
  induction nodes with
  | nil => simp [nodePolynomial]
  | cons a nodes ih =>
    change ((X-C a)*nodePolynomial nodes).eval x = 0 ↔ x ∈ a :: nodes
    simp [ih, sub_eq_zero]

/-- Every rival in the closed contact box has the corner's readings.
The rival weights need no sign assumption for this implication because
its test polynomial vanishes at every listed rival atom. -/
theorem unique_boundary_rival (nodes : List ℝ) (hn : ∀ a ∈ nodes, 0 ≤ a)
    (u v : Fin (2*nodes.length) → ℝ) (left right r : ℝ) (hr : 0 ≤ r)
    (hv : ∀ i, |v i - u i| ≤ r)
    (S : Finset ℝ) (w : ℝ → ℝ) (hc : S.card = nodes.length)
    (hw : ∀ y ∈ S, 0 < w y) (hint : ∀ y ∈ S, 0 < y)
    (hcorner : ∀ k ≤ 2*nodes.length,
      increment (withEndpoints left right (corner u r)) k = atomicMoment S w k)
    {ι : Type*} [Fintype ι] (m x : ι → ℝ) (hx : ∀ i, x i ∈ nodes)
    (hrival : ∀ k ≤ 2*nodes.length, increment (withEndpoints left right v) k =
      ∑ i, m i * (x i)^k) :
    nodes.toFinset = S ∧ v = corner u r := by
  classical
  let c := withEndpoints left right (corner u r)
  let z := withEndpoints left right v
  let J := incrementFunctional (squareCoeffs nodes)
  have hzero : J z = 0 := by
    rw [show J z = _ from node_test_atomic nodes z Finset.univ m x hrival]
    simp [nodePolynomial_eval_zero (hx _)]
  have hcval : J c = ∑ y ∈ S, w y * ((nodePolynomial nodes).eval y)^2 :=
    node_test_atomic nodes c S w id hcorner
  have hle := (node_corner_minimizes nodes hn u v r left right hr hv).2
  change J c ≤ J z at hle
  have hnn : ∀ y ∈ S, 0 ≤ w y * ((nodePolynomial nodes).eval y)^2 :=
    fun y hy => mul_nonneg (hw y hy).le (sq_nonneg _)
  have heq : J c = J z := le_antisymm hle (by rw [hzero, hcval]; exact Finset.sum_nonneg hnn)
  have hsum : ∑ y ∈ S, w y * ((nodePolynomial nodes).eval y)^2 = 0 :=
    hcval.symm.trans (heq.trans hzero)
  have hs : S ⊆ nodes.toFinset := by
    intro y hy
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum y hy
    have hsquare := (mul_eq_zero.mp hh).resolve_left (hw y hy).ne'
    exact List.mem_toFinset.mpr ((eval_zero_iff_mem nodes y).mp
      ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsquare))
  have heqS := Finset.eq_of_subset_of_card_le hs (nodes.toFinset_card_le.trans_eq hc.symm)
  refine ⟨heqS.symm, node_corner_unique nodes (fun y hy => hint y ?_) u v r left right hv heq⟩
  exact heqS ▸ List.mem_toFinset.mpr hy

/-- A support with at most n nonnegative nodes admits a nonnegative list
of length n covering every atom. -/
theorem pad_rival {n : ℕ} (T : Finset ℝ) (ht : T.card ≤ n)
    (hn : ∀ x ∈ T, 0 ≤ x) :
    ∃ nodes : List ℝ, nodes.length = n ∧
      (∀ x ∈ nodes, 0 ≤ x) ∧ ∀ x ∈ T, x ∈ nodes := by
  classical
  refine ⟨T.toList ++ List.replicate (n-T.card) (1/2 : ℝ), ?_, ?_, ?_⟩
  · simp only [List.length_append, Finset.length_toList, List.length_replicate]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hn x (Finset.mem_toList.mp h)
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      norm_num
  · exact fun x hx => List.mem_append_left _ (Finset.mem_toList.mpr hx)

/-- The closed-box conclusion for a rival with at most n distinct atoms.
An endpoint or a missing mode is permitted in the rival description. -/
theorem unique_rival_of_card_le {n : ℕ} (u v : Fin (2*n) → ℝ) (left right r : ℝ)
    (hr : 0 ≤ r) (hv : ∀ i, |v i - u i| ≤ r)
    (S : Finset ℝ) (w : ℝ → ℝ) (hc : S.card = n)
    (hw : ∀ y ∈ S, 0 < w y) (hint : ∀ y ∈ S, 0 < y)
    (hcorner : ∀ k ≤ 2*n,
      increment (withEndpoints left right (corner u r)) k = atomicMoment S w k)
    (T : Finset ℝ) (b : ℝ → ℝ) (ht : T.card ≤ n) (hn : ∀ y ∈ T, 0 ≤ y)
    (hrival : ∀ k ≤ 2*n, increment (withEndpoints left right v) k = atomicMoment T b k) :
    v = corner u r := by
  classical
  obtain ⟨nodes, hlen, hnonneg, hcover⟩ := pad_rival T ht hn
  cases hlen
  apply (unique_boundary_rival nodes hnonneg u v left right r hr hv S w hc hw hint hcorner
    (fun i : T => b i) (fun i : T => (i : ℝ)) (fun i => hcover i i.property) ?_).2
  intro k hk
  rw [hrival k hk]
  exact T.sum_subtype (by simp) (fun y => b y * y^k)

#print axioms unique_boundary_rival
#print axioms unique_rival_of_card_le

end

end BoundaryUniqueness
