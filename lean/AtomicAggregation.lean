import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Distinct support for finite nonnegative atomic measures on the unit interval -/

namespace AtomicAggregation

open scoped BigOperators

/-- Dropping zero weights and summing weights at repeated nodes preserves
every moment, including the total mass at degree zero. -/
theorem aggregate_moments {k : ℕ} (x w : Fin k → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ i, 0 ≤ w i) :
    ∃ (S : Finset ℝ) (W : ℝ → ℝ),
      (∀ a ∈ S, 0 < W a) ∧ (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ j : ℕ, ∑ i, w i * (x i)^j = ∑ a ∈ S, W a * a^j := by
  classical
  let A := Finset.univ.filter (fun i => 0 < w i)
  let S := A.image x
  let W (a : ℝ) := ∑ i ∈ A.filter (fun i => x i = a), w i
  refine ⟨S, W, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.sum_pos' (fun j _ => hw j)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hx i
  · intro j
    symm
    calc
      ∑ a ∈ S, W a * a^j = ∑ a ∈ S, ∑ i ∈ A.filter (fun i => x i = a), w i * (x i)^j := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [W]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ A, w i * (x i)^j := Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem x hi) _
      _ = ∑ i, w i * (x i)^j := by
        apply Finset.sum_filter_of_ne
        intro i _ h
        exact lt_of_le_of_ne (hw i) (fun hz => h (by rw [← hz, zero_mul]))

#print axioms aggregate_moments

end AtomicAggregation
