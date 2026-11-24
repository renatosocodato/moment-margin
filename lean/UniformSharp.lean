import MachineCheckedBoundary
import BoundaryUniqueness
import TargetPositivity

/-! Sharp separation in the uniform-grid reading box. -/

open Matrix Set AlternatingCorner BoundaryRealization
open MeasureTheory

namespace UniformSharp
noncomputable section

/-- Atomic increment model of the normalized rival closure. -/
def Rival {n : ℕ} (v : Fin (2*n) → ℝ) : Prop :=
  ∃ S : Finset ℝ, ∃ w : ℝ → ℝ, S.card ≤ n ∧
    (∀ x ∈ S, 0 ≤ w x) ∧ (∀ x ∈ S, x ∈ Icc (0 : ℝ) 1) ∧
    ∀ k ≤ 2*n, RivalExclusion.increment (withEndpoints 0 1 v) k = atomicMoment S w k

def InBox {n : ℕ} (u v : Fin (2*n) → ℝ) (r : ℝ) : Prop :=
  ∀ i, |v i - u i| ≤ r

theorem excludes {n : ℕ} (u v : Fin (2*n) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hv : Rival v) (hbox : InBox u v r)
    (hH : (hankel (n+1) (SharpBoundary.moments u r)).PosDef) : False := by
  classical
  obtain ⟨S,w,hS,_,hx,hm⟩ := hv
  obtain ⟨nodes,hlen,hn,hcover⟩ :=
    BoundaryUniqueness.pad_rival S hS (fun x h => (hx x h).1)
  cases hlen
  refine RivalExclusion.excludes_rival nodes hn u v 0 1 r hr hbox
    (fun i : S => w i) (fun i : S => (i : ℝ)) (fun i => hcover i i.property) ?_ ?_
  · intro k hk
    rw [hm k (by omega)]
    exact S.sum_subtype (by simp) (fun x => w x * x^k)
  · intro a ha
    simpa [SharpBoundary.moments, SharpBoundary.readings, RivalExclusion.hankelForm,
      dotProduct, mulVec, hankel, Finset.mul_sum, mul_assoc] using
      hH.dotProduct_mulVec_pos ha

private theorem abs_displacement {n : ℕ} (u : Fin (2*n) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (i : Fin (2*n)) : |corner u r i - u i| = r := by
  unfold corner
  rw [add_sub_cancel_left, abs_mul, abs_neg_one_pow, abs_of_nonneg hr, one_mul]

/-- The first positive Hankel singularity gives the unique closest rival
reading and the exact two-sided overlap threshold. -/
theorem sharp_box {n : ℕ} (hn : 0 < n) (u : Fin (2*n) → ℝ)
    (hH : (hankel (n+1) (SharpBoundary.moments u 0)).PosDef)
    (hK : (localizing n (SharpBoundary.moments u 0)).PosDef) :
    ∃ r : ℝ, IsLeast {t | 0 < t ∧ (hankel (n+1) (SharpBoundary.moments u t)).det = 0} r ∧
      Rival (corner u r) ∧ InBox u (corner u r) r ∧
      (∀ v, Rival v → InBox u v r → v = corner u r) ∧
      (∀ ε : ℝ, (∃ v y, Rival v ∧ InBox u y ε ∧ InBox v y ε) ↔ r/2 ≤ ε) := by
  obtain ⟨r,hr,hpre,_,_,S,w,hcard,hsupp,_,hm,_⟩ :=
    MachineCheckedBoundary.first_singular_realized hn u (h := 1) (by norm_num) hH hK
  have hr0 : 0 < r := hr.1.1
  have hw : ∀ x ∈ S, 0 < w x := fun x hx => (hsupp x hx).2.1
  have hSr : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 :=
    fun x hx => Ioo_subset_Icc_self (hsupp x hx).1
  have hR : Rival (corner u r) := ⟨S,w,hcard.le,fun x hx => (hw x hx).le,hSr,hm⟩
  refine ⟨r,hr,hR,fun i => (abs_displacement u hr0.le i).le, ?_, ?_⟩
  · intro v hv hbox
    obtain ⟨T,b,ht,_,hx,hvr⟩ := hv
    exact BoundaryUniqueness.unique_rival_of_card_le u v 0 1 r hr0.le hbox
      S w hcard hw (fun x hx => (hsupp x hx).1.1) hm T b ht
      (fun x hx' => (hx x hx').1) hvr
  · intro ε
    constructor
    · rintro ⟨v,y,hv,hu,hvy⟩
      have hε : 0 ≤ ε := (abs_nonneg _).trans (hu ⟨0, by omega⟩)
      by_contra hbad
      have hlt : 2*ε < r := by linarith
      have hb : InBox u v (2*ε) := by
        intro i
        calc
          |v i-u i| = |(v i-y i)+(y i-u i)| := by congr 1; ring
          _ ≤ |v i-y i|+|y i-u i| := abs_add_le _ _
          _ ≤ 2*ε := by
            have he := hvy i
            rw [abs_sub_comm] at he
            linarith [hu i]
      exact excludes u v (by positivity) hv hb (hpre _ ⟨by positivity,hlt⟩).1
    · intro hε
      let y : Fin (2*n) → ℝ := fun i => (u i + corner u r i)/2
      refine ⟨corner u r,y,hR,?_,?_⟩
      · intro i
        have he : y i-u i = (corner u r i-u i)/2 := by dsimp [y]; ring
        rw [he, abs_div, abs_displacement u hr0.le, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact hε
      · intro i
        have he : y i-corner u r i = (u i-corner u r i)/2 := by dsimp [y]; ring
        rw [he, abs_div, abs_sub_comm (u i), abs_displacement u hr0.le,
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact hε

/-- Infinite support gives the strict initial moment-matrix hypotheses. -/
theorem target_positive {n : ℕ} (u : Fin (2*n) → ℝ)
    (μ : Measure TargetPositivity.UnitInterval) [IsFiniteMeasure μ]
    (hs : μ.support.Infinite)
    (hm : ∀ k ≤ 2*n, SharpBoundary.moments u 0 k = TargetPositivity.moment μ k) :
    (hankel (n+1) (SharpBoundary.moments u 0)).PosDef ∧
      (localizing n (SharpBoundary.moments u 0)).PosDef := by
  have hH : hankel (n+1) (SharpBoundary.moments u 0) = hankel (n+1) (TargetPositivity.moment μ) := by
    ext i j
    exact hm _ (by have := i.isLt; have := j.isLt; omega)
  have hK : localizing n (SharpBoundary.moments u 0) = localizing n (TargetPositivity.moment μ) := by
    ext i j
    change _ - _ = _ - _
    apply congrArg₂ (· - ·) <;> apply hm <;> have := i.isLt <;> have := j.isLt <;> omega
  rw [hH,hK]
  exact TargetPositivity.target_matrices_posDef μ hs n

#print axioms excludes
#print axioms sharp_box
#print axioms target_positive
end
end UniformSharp
