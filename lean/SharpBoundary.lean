import FirstContact
import BoundaryRealization
import RivalExclusion

/-!
# The first singular alternating corner is attained by finite positive modes

The only moment existence input is the even truncated Hausdorff sufficiency
statement, displayed as an explicit hypothesis. The curve, endpoint readings,
Hankel and localizing matrices, atomic support and exponential readings are
the same objects as in the component theorems.
-/

open Set Matrix BigOperators AlternatingCorner BoundaryRealization

namespace SharpBoundary

noncomputable section

/-- The alternating corner, sampled between the normalized endpoints 0 and 1. -/
def readings {n : ℕ} (u : Fin (2*n) → ℝ) (r : ℝ) : Fin (2*n+2) → ℝ :=
  withEndpoints 0 1 (corner u r)

/-- The signed successive increments in the fixed-endpoint readings. -/
def moments {n : ℕ} (u : Fin (2*n) → ℝ) (r : ℝ) : ℕ → ℝ :=
  RivalExclusion.increment (readings u r)

/-- Sufficiency of joint positive semidefiniteness for a finite positive
representing measure through even degree 2n. -/
def HausdorffSuffices (n : ℕ) : Prop :=
  ∀ d : ℕ → ℝ, (hankel (n+1) d).PosSemidef → (localizing n d).PosSemidef →
    ∃ (S : Finset ℝ) (w : ℝ → ℝ), (∀ x ∈ S, 0 < w x) ∧
      (∀ x ∈ S, x ∈ Icc (0 : ℝ) 1) ∧ ∀ k ≤ 2*n, d k = atomicMoment S w k

theorem moments_affine {n : ℕ} (hn : 0 < n) (u : Fin (2*n) → ℝ)
    (r : ℝ) {k : ℕ} (hk : k ≤ 2*n) :
    moments u r k = moments u 0 k + r * incrementSlope n k := by
  let i : Fin (2*n+1) := ⟨k, by omega⟩
  have h := corner_increment hn 0 1 u r i
  have hu : corner u 0 = u := by funext j; simp [corner]
  have hk' : k < 2*n+1 := by omega
  simpa only [moments, readings, RivalExclusion.increment, dif_pos hk', hu] using h

private theorem hankel_hermitian (n : ℕ) (d : ℕ → ℝ) : (hankel n d).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [hankel, Nat.add_comm]

private theorem affine_H {n : ℕ} (hn : 0 < n) (u : Fin (2*n) → ℝ) (r : ℝ) :
    FirstContact.ray (hankel (n+1) (moments u 0)) (hankel (n+1) (incrementSlope n)) r =
      hankel (n+1) (moments u r) := by
  ext i j
  exact (moments_affine hn u r (by have := i.isLt; have := j.isLt; omega)).symm

private theorem affine_K {n : ℕ} (hn : 0 < n) (u : Fin (2*n) → ℝ) (r : ℝ) :
    FirstContact.ray (localizing n (moments u 0)) (localizing n (incrementSlope n)) r =
      localizing n (moments u r) := by
  ext i j
  change _ = moments u r (i.val+j.val+1) - moments u r (i.val+j.val+2)
  rw [moments_affine hn u r (by have := i.isLt; have := j.isLt; omega),
      moments_affine hn u r (by have := i.isLt; have := j.isLt; omega)]
  simp [FirstContact.ray, localizing, hankel]
  ring

/-- Extend the reading vector constantly beyond its last index for telescoping. -/
private def extend {n : ℕ} (z : Fin (2*n+2) → ℝ) (j : ℕ) : ℝ :=
  z ⟨min j (2*n+1), by omega⟩

private theorem extend_increment {n : ℕ} (z : Fin (2*n+2) → ℝ) (k : ℕ) :
    extend z (k+1) - extend z k = RivalExclusion.increment z k := by
  by_cases hk : k < 2*n+1
  · simp only [RivalExclusion.increment, dif_pos hk, extend, min_eq_left (by omega : k+1 ≤ 2*n+1),
      min_eq_left hk.le]
    rfl
  · simp [RivalExclusion.increment, hk, extend, min_eq_right (by omega : 2*n+1 ≤ k),
      min_eq_right (by omega : 2*n+1 ≤ k+1)]

/-- The first positive singularity is a singularity of H; K stays strictly
positive at contact. That corner realizes exactly n distinct finite positive
modes, with every reading including the final normalization reproduced. -/
theorem first_singular_corner {n : ℕ} (hn : 0 < n) (u : Fin (2*n) → ℝ)
    {h : ℝ} (hh : 0 < h) (hausdorff : HausdorffSuffices n)
    (hH₀ : (hankel (n+1) (moments u 0)).PosDef)
    (hK₀ : (localizing n (moments u 0)).PosDef) :
    ∃ r : ℝ, IsLeast {t | 0 < t ∧ (hankel (n+1) (moments u t)).det = 0} r ∧
      (∀ t ∈ Ico 0 r, (hankel (n+1) (moments u t)).PosDef ∧ (localizing n (moments u t)).PosDef) ∧
      (hankel (n+1) (moments u r)).PosSemidef ∧ (localizing n (moments u r)).PosDef ∧
      ∃ (S : Finset ℝ) (w : ℝ → ℝ), S.card = n ∧
        (∀ x ∈ S, x ∈ Ioo (0 : ℝ) 1 ∧ 0 < w x ∧ 0 < -Real.log x / h ∧ 0 < w x / (1-x)) ∧
        Set.InjOn (fun x => -Real.log x / h) (S : Set ℝ) ∧
        (∀ k ≤ 2*n, moments u r k = atomicMoment S w k) ∧
        ∀ j : Fin (2*n+2), readings u r j = ∑ x ∈ S, (w x / (1 - x)) *
          (1 - Real.exp (-(-Real.log x / h) * (j.val * h))) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let n := m+1
  obtain ⟨r, hr, hb, hH, hK, hdet⟩ := FirstContact.exists_first_contact
    (hankel (n+1) (moments u 0)) (hankel (n+1) (incrementSlope n))
    (localizing n (moments u 0)) (localizing n (incrementSlope n))
    hH₀ hK₀ (hankel_hermitian _ _) (hankel_hermitian _ _) (0 : Fin (n+1))
    (by norm_num [hankel, incrementSlope])
  have hHR := affine_H (n := n) hn u
  have hKR := affine_K (n := n) hn u
  simp only [hHR, hKR] at hb hH hK hdet
  obtain ⟨S, w, hw, hS, hrep⟩ := hausdorff _ hH hK
  have hKN := localizing_nonsingular_on_ray (m := m) (moments u 0) (moments u r) hr.le
    (fun _ hk => moments_affine hn u r hk) hK₀ S w hw hS hrep
  have hHD := hdet.resolve_right hKN
  have hKP := hK.posDef_iff_det_ne_zero.mpr hKN
  have hleast : IsLeast {t | 0 < t ∧ (hankel (n+1) (moments u t)).det = 0} r := by
    refine ⟨⟨hr, hHD⟩, ?_⟩
    intro t ht
    by_contra! hearly
    have hs := (hb t ⟨ht.1.le, hearly⟩).1
    exact hs.posSemidef.posDef_iff_det_ne_zero.mp hs ht.2
  let z := readings u r
  let d := fun k => extend z (k+1) - extend z k
  have hd : d = moments u r := funext (extend_increment z)
  have hzero : extend z 0 = 0 := by simp [extend, z, readings, withEndpoints]
  obtain ⟨hc, hx, hdistinct, hz⟩ := boundary_realization (n := n) (extend z) S w hh hzero hw hS
    (show ∀ k ≤ 2*n, d k = atomicMoment S w k by rw [hd]; exact hrep)
    (show (hankel (n+1) d).det = 0 by rw [hd]; exact hHD)
    (show (localizing n d).PosDef by rw [hd]; exact hKP)
  refine ⟨r, hleast, hb, hH, hKP, S, w, hc, fun x hmem =>
    ⟨(hx x hmem).1, hw x hmem, (hx x hmem).2⟩, hdistinct, hrep, ?_⟩
  intro j
  have hj : j.val ≤ 2*n+1 := Nat.le_of_lt_succ j.isLt
  have hj' : j.val ≤ 2*m.succ+1 := hj
  simpa only [extend, min_eq_left hj'] using hz j.val hj

#print axioms first_singular_corner

end

end SharpBoundary
