import SharpBoundary
import HausdorffCriterion

/-! Discharge the even moment criterion in the first-contact realization. -/

open Set Matrix AlternatingCorner BoundaryRealization

namespace MachineCheckedBoundary

noncomputable section

/-- First positive singularity of the Hankel matrix of the alternating
readings, with no moment-existence hypothesis. The central Hankel and
localizing matrices are both assumed positive definite. -/
theorem first_singular_realized {n : ℕ} (hn : 0 < n) (u : Fin (2*n) → ℝ)
    {h : ℝ} (hh : 0 < h)
    (hH₀ : (hankel (n+1) (SharpBoundary.moments u 0)).PosDef)
    (hK₀ : (localizing n (SharpBoundary.moments u 0)).PosDef) :
    ∃ r : ℝ, IsLeast {t | 0 < t ∧ (hankel (n+1) (SharpBoundary.moments u t)).det = 0} r ∧
      (∀ t ∈ Ico 0 r, (hankel (n+1) (SharpBoundary.moments u t)).PosDef ∧
        (localizing n (SharpBoundary.moments u t)).PosDef) ∧
      (hankel (n+1) (SharpBoundary.moments u r)).PosSemidef ∧
      (localizing n (SharpBoundary.moments u r)).PosDef ∧
      ∃ (S : Finset ℝ) (w : ℝ → ℝ), S.card = n ∧
        (∀ x ∈ S, x ∈ Ioo (0 : ℝ) 1 ∧ 0 < w x ∧ 0 < -Real.log x / h ∧ 0 < w x / (1-x)) ∧
        Set.InjOn (fun x => -Real.log x / h) (S : Set ℝ) ∧
        (∀ k ≤ 2*n, SharpBoundary.moments u r k = atomicMoment S w k) ∧
        ∀ j : Fin (2*n+2), SharpBoundary.readings u r j = ∑ x ∈ S, (w x / (1 - x)) *
          (1 - Real.exp (-(-Real.log x / h) * (j.val * h))) :=
  SharpBoundary.first_singular_corner hn u hh
    (fun d hH hK => (HausdorffCriterion.hausdorff_iff d).mp ⟨hH,hK⟩) hH₀ hK₀

#print axioms first_singular_realized

end
end MachineCheckedBoundary
