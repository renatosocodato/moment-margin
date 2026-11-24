import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Convex duality for the truncated Hausdorff moment problem

Coordinates are indexed from degree zero through degree `n`. The normalized
moment cone section is the convex hull of the compact interval moment curve.
-/

namespace HausdorffDual

open Set
open scoped BigOperators

abbrev Coordinates (n : ℕ) := Fin (n+1) → ℝ

def curve (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : Coordinates n := fun j => (x : ℝ)^j.val

def pairing {n : ℕ} (c y : Coordinates n) : ℝ := ∑ j, c j * y j

def PolynomialPositive {n : ℕ} (y : Coordinates n) : Prop :=
  ∀ c : Coordinates n,
    (∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ pairing c (curve n x)) → 0 ≤ pairing c y

private abbrev Parameters (k : ℕ) :=
  (stdSimplex ℝ (Fin k)) × (Fin k → Set.Icc (0 : ℝ) 1)

private noncomputable def mixture (n k : ℕ) (p : Parameters k) : Coordinates n :=
  ∑ i, (p.1.val i) • curve n (p.2 i)

private theorem continuous_mixture (n k : ℕ) : Continuous (mixture n k) := by
  unfold mixture
  apply continuous_finsetSum
  intro i _
  apply Continuous.smul (f := fun p : Parameters k => p.1.val i)
    (g := fun p : Parameters k => curve n (p.2 i))
  · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  · apply continuous_pi
    intro j
    exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).pow j.val

/-- The moment hull is compact. Carathéodory bounds the number of nodes by
the ambient dimension plus one, so only finitely many compact parameter
spaces (simplex weights and interval nodes) are needed. -/
theorem compact_moment_hull (n : ℕ) : IsCompact (convexHull ℝ (range (curve n))) := by
  classical
  have hEq : convexHull ℝ (range (curve n)) =
      ⋃ k : Fin (n+3), range (mixture n k.val) := by
    ext y
    constructor
    · intro h
      obtain ⟨ι, inst, z, w, hz, hzInd, hw, hwSum, hSum⟩ :=
        eq_pos_convex_span_of_mem_convexHull h
      letI := inst
      have bound := hzInd.card_le_finrank_succ
      have hdim := Submodule.finrank_le (vectorSpan ℝ (range z))
      have hdim' : Module.finrank ℝ (Coordinates n) = n+1 := by
        simp [Coordinates]
      let k : Fin (n+3) := ⟨Fintype.card ι, Nat.lt_succ_of_le
        (bound.trans (Nat.add_le_add_right (hdim.trans_eq hdim') 1))⟩
      let e := (Fintype.equivFin ι).symm
      have hnode (i : ι) : ∃ x, curve n x = z i := hz ⟨i, rfl⟩
      choose node hnode using hnode
      refine mem_iUnion.mpr ⟨k, ?_⟩
      let weight : stdSimplex ℝ (Fin k.val) :=
        ⟨fun i => w (e i), fun i => (hw (e i)).le, (e.sum_comp w).trans hwSum⟩
      refine ⟨(weight, fun i => node (e i)), ?_⟩
      change (∑ i, w (e i) • curve n (node (e i))) = y
      simp only [hnode]
      exact (e.sum_comp (fun i => w i • z i)).trans hSum
    · intro h
      obtain ⟨k, p, rfl⟩ := mem_iUnion.mp h
      exact mem_convexHull_of_exists_fintype p.1.val (fun i => curve n (p.2 i))
        p.1.property.1 p.1.property.2 (fun i => ⟨_, rfl⟩) rfl
  rw [hEq]
  exact isCompact_iUnion fun k => isCompact_range (continuous_mixture n k.val)

/-- A separating linear functional yields the coefficients of the polynomial
separator after subtracting its threshold in the constant coordinate. -/
private theorem separator_coefficients {n : ℕ} (f : StrongDual ℝ (Coordinates n)) (b : ℝ) :
    ∃ c : Coordinates n, ∀ y, pairing c y = f y - b*y 0 := by
  classical
  let a : Coordinates n := fun i => f (Pi.single i 1)
  refine ⟨fun i => a i - (Pi.single (0 : Fin (n+1)) b : Coordinates n) i, ?_⟩
  intro y
  have hExpand : (∑ i, y i • (Pi.single i (1 : ℝ) : Coordinates n)) = y := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have ha : ∑ i, a i * y i = f y := by
    conv_rhs => rw [← hExpand, map_sum]
    simp [a, mul_comm, map_smul]
  simp [pairing, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, ha]

/-- Every normalized functional nonnegative on all interval-nonnegative
polynomials through degree `n` is represented by finitely many nonnegative
weights and nodes in the closed interval, including its endpoints. -/
theorem finite_atomic_of_polynomialPositive {n : ℕ} (y : Coordinates n)
    (h₀ : y 0 = 1) (hpos : PolynomialPositive y) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (x : Fin k → Set.Icc (0 : ℝ) 1),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ j, ∑ i, w i * (x i : ℝ)^j.val = y j := by
  classical
  have hy : y ∈ convexHull ℝ (range (curve n)) := by
    by_contra h
    obtain ⟨f, b, hyb, hb⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (compact_moment_hull n).isClosed h
    obtain ⟨c, hc⟩ := separator_coefficients f b
    have hnonneg := hpos c (fun x => by
      rw [hc]
      have hx := hb _ (subset_convexHull ℝ _ (mem_range_self x))
      simpa [curve] using sub_nonneg.mpr hx.le)
    rw [hc, h₀, mul_one] at hnonneg
    exact (not_lt_of_ge (sub_nonneg.mp hnonneg)) hyb
  obtain ⟨ι, inst, w, z, hw, hwSum, hz, hSum⟩ := mem_convexHull_iff_exists_fintype.mp hy
  letI := inst
  choose x hx using hz
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => w (e i), fun i => x (e i),
    fun i => hw _, (e.sum_comp w).trans hwSum, ?_⟩
  intro j
  have h := congrFun hSum j
  rw [← e.sum_comp (fun i => w i • z i)] at h
  simpa [Finset.sum_apply, ← hx, curve] using h

#print axioms compact_moment_hull
#print axioms finite_atomic_of_polynomialPositive

end HausdorffDual
