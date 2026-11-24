import CaputoBracket
import SharpBoundary

/-! # Identification of the Caputo corner determinant with the uniform-grid Hankel determinant -/

namespace CaputoUniformLink

open CaputoRational BoundaryRealization

/-- The four free, peak-normalized readings between the fixed endpoints 0 and 1. -/
noncomputable def freeReadings (m : Five ℝ) : Fin (2*2) → ℝ :=
  let u (a : ℝ) := (1-a)/(1-m.e)
  ![u m.a, u m.b, u m.c, u m.d]

/-- Moments of orders zero through four, in the scalar certificate convention. -/
def firstFive (d : ℕ → ℝ) : Five ℝ := ⟨d 0, d 1, d 2, d 3, d 4⟩

private theorem det_firstFive (d : ℕ → ℝ) :
    hankelDet (firstFive d) = (hankel 3 d).det := by
  rw [Matrix.det_fin_three]
  norm_num [hankel, firstFive, hankelDet]
  ring

/-- The five corner increments are the successive differences of the
displaced readings, with the same endpoint conventions at indices 0 and 5. -/
theorem five_moments (m : Five ℝ) (r : ℝ) :
    firstFive (SharpBoundary.moments (n := 2) (freeReadings m) r) =
      cornerIncrements (normalizedIncrements m) r := by
  let u := freeReadings m
  let z := SharpBoundary.readings (n := 2) u r
  have hz0 : z 0 = 0 := rfl
  have hz1 : z 1 = u 0 + (-1:ℝ)^1*r := rfl
  have hz2 : z 2 = u 1 + (-1:ℝ)^2*r := rfl
  have hz3 : z 3 = u 2 + (-1:ℝ)^3*r := rfl
  have hz4 : z 4 = u 3 + (-1:ℝ)^4*r := rfl
  have hz5 : z 5 = 1 := rfl
  change Five.mk (z 1-z 0) (z 2-z 1) (z 3-z 2) (z 4-z 3) (z 5-z 4) = _
  rw [hz0, hz1, hz2, hz3, hz4, hz5]
  have hu0 : u 0 = (1-m.a)/(1-m.e) := rfl
  have hu1 : u 1 = (1-m.b)/(1-m.e) := rfl
  have hu2 : u 2 = (1-m.c)/(1-m.e) := rfl
  have hu3 : u 3 = (1-m.d)/(1-m.e) := rfl
  rw [hu0, hu1, hu2, hu3]
  change Five.mk _ _ _ _ _ = Five.mk _ _ _ _ _
  congr 1 <;> norm_num [cornerIncrements, normalizedIncrements] <;> ring

/-- Scalar and matrix determinants coincide at every radius and every tuple
of raw moments. -/
theorem rayDet_eq_uniform (m : Five ℝ) (r : ℝ) :
    CaputoBracket.rayDet (normalizedIncrements m) r =
      (hankel 3 (SharpBoundary.moments (n := 2) (freeReadings m) r)).det := by
  unfold CaputoBracket.rayDet
  rw [← five_moments, det_firstFive]

/-- For the four free normalized Caputo readings, the least positive
singularity of the uniform-grid Hankel matrix lies inside the rational bracket. -/
theorem first_uniform_singularity (m : Five ℝ) (h : MomentBox m) :
    ∃ r : ℝ, (rMinus : ℝ) < r ∧ r < (rPlus : ℝ) ∧
      IsLeast {t : ℝ | 0 < t ∧
        (hankel 3 (SharpBoundary.moments (n := 2) (freeReadings m) t)).det = 0} r := by
  obtain ⟨r, hl, hu, hz, hb⟩ := CaputoBracket.first_zero_in_bracket m h
  have hr : 0 < r := lt_trans (by norm_num [rMinus]) hl
  refine ⟨r, hl, hu, ⟨hr, (rayDet_eq_uniform m r).symm.trans hz⟩, ?_⟩
  intro t ht
  by_contra! htr
  have hp := hb t ht.1.le htr
  rw [rayDet_eq_uniform, ht.2] at hp
  exact (lt_irrefl _) hp

#print axioms five_moments
#print axioms rayDet_eq_uniform
#print axioms first_uniform_singularity

end CaputoUniformLink
