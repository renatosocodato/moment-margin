import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp

/-!
# First joint contact of two symmetric affine matrix rays

A decreasing diagonal entry supplies a finite upper bound. Compactness of the
unit sphere makes the first loss of strict positivity attainable. Continuity of
each quadratic form then gives positive semidefiniteness at that same time.
-/

open Matrix Set Metric

namespace FirstContact

noncomputable section

/-- Affine matrix path with intercept `A` and slope `D`. -/
def ray {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) := A + t • D

private theorem ray_symm {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (t : ℝ) : (ray A D t).IsHermitian :=
  hA.add (hD.smul (IsSelfAdjoint.all t))

private theorem closed_loss {n : ℕ} (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hF : Continuous F) (hS : ∀ t, (F t).IsHermitian) :
    IsClosed {t | ¬ (F t).PosDef} := by
  let U := sphere (0 : Fin n → ℝ) 1
  let Q (p : ℝ × U) := (p.2.val ⬝ᵥ (F p.1 *ᵥ p.2.val))
  have hv : Continuous (fun p : ℝ × U => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hQ : Continuous Q := hv.dotProduct ((hF.comp continuous_fst).matrix_mulVec hv)
  have eqset : {t | ¬ (F t).PosDef} =
      Prod.fst '' {p : ℝ × U | Q p ≤ 0} := by
    ext t
    constructor
    · intro hloss
      have hbad : ∃ x : Fin n → ℝ, x ≠ 0 ∧ x ⬝ᵥ (F t *ᵥ x) ≤ 0 := by
        by_contra! h
        exact hloss (.of_dotProduct_mulVec_pos (hS t) (fun {x} hx => by simpa using h x hx))
      obtain ⟨x, hx, hq⟩ := hbad
      let v : U := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
      refine ⟨(t, v), ?_, rfl⟩
      change (‖x‖⁻¹ • x) ⬝ᵥ (F t *ᵥ (‖x‖⁻¹ • x)) ≤ 0
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) <|
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hq
    · rintro ⟨⟨s, v⟩, hq, rfl⟩ hpd
      have hvn : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
      have hv0 : v.val ≠ 0 := by intro he; simp [he] at hvn
      exact (not_lt_of_ge hq) (by simpa [Q] using hpd.dotProduct_mulVec_pos hv0)
  rw [eqset]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le hQ continuous_const)

private theorem psd_at_endpoint {n : ℕ} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : Continuous F) {r : ℝ} (hr : 0 < r) (hS : (F r).IsHermitian)
    (hbefore : ∀ t ∈ Ico 0 r, (F t).PosDef) : (F r).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg hS
  intro x
  have hq : Continuous (fun t => star x ⬝ᵥ (F t *ᵥ x)) :=
    continuous_const.dotProduct (hF.matrix_mulVec continuous_const)
  have hclosed := isClosed_le (continuous_const (y := (0 : ℝ))) hq
  have hsub : Ico 0 r ⊆ {t | 0 ≤ star x ⬝ᵥ (F t *ᵥ x)} :=
    fun t ht => (hbefore t ht).posSemidef.dotProduct_mulVec_nonneg x
  have hend := closure_minimal hsub hclosed
  rw [closure_Ico hr.ne] at hend
  exact hend ⟨hr.le, le_rfl⟩

/-- From two positive definite intercepts and symmetric slopes, a negative
diagonal slope of the first ray forces a positive first singular parameter.
Both matrices are positive semidefinite there and positive definite earlier. -/
theorem exists_first_contact {m n : ℕ} (A D : Matrix (Fin m) (Fin m) ℝ)
    (B E : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hD : D.IsHermitian) (hE : E.IsHermitian) (i : Fin m) (hi : D i i < 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ Ico 0 r, (ray A D t).PosDef ∧ (ray B E t).PosDef) ∧
      (ray A D r).PosSemidef ∧ (ray B E r).PosSemidef ∧
      ((ray A D r).det = 0 ∨ (ray B E r).det = 0) := by
  have cA : Continuous (ray A D) := by unfold ray; fun_prop
  have cB : Continuous (ray B E) := by unfold ray; fun_prop
  let S : Set ℝ := Ici 0 ∩ ({t | ¬ (ray A D t).PosDef} ∪ {t | ¬ (ray B E t).PosDef})
  have hclosed : IsClosed S := isClosed_Ici.inter <|
    (closed_loss _ cA (ray_symm hA.isHermitian hD)).union
      (closed_loss _ cB (ray_symm hB.isHermitian hE))
  let T := A i i / (- D i i)
  have hT : T ∈ S := by
    refine ⟨(div_pos hA.diag_pos (neg_pos.mpr hi)).le, Or.inl ?_⟩
    intro h
    have hentry : A i i + T * D i i = 0 := by
      dsimp [T]
      field_simp [hi.ne]
      ring
    have hpositive : 0 < A i i + T * D i i := h.diag_pos
    rw [hentry] at hpositive
    exact lt_irrefl _ hpositive
  have hleast := hclosed.isLeast_csInf ⟨T, hT⟩ ⟨0, fun _ ht => ht.1⟩
  let r := sInf S
  have hrmem : r ∈ S := hleast.1
  have hzero : (0 : ℝ) ∉ S := by
    simpa [S, ray] using And.intro hA hB
  have hr : 0 < r := lt_of_le_of_ne hrmem.1 (fun he => hzero (he ▸ hrmem))
  have hbefore (t : ℝ) (ht : t ∈ Ico 0 r) :
      (ray A D t).PosDef ∧ (ray B E t).PosDef := by
    by_contra! hbad
    have htS : t ∈ S := ⟨ht.1, by tauto⟩
    exact (not_le_of_gt ht.2) (hleast.2 htS)
  have pA := psd_at_endpoint cA hr (ray_symm hA.isHermitian hD r) (fun t ht => (hbefore t ht).1)
  have pB := psd_at_endpoint cB hr (ray_symm hB.isHermitian hE r) (fun t ht => (hbefore t ht).2)
  refine ⟨r, hr, hbefore, pA, pB, ?_⟩
  rcases hrmem.2 with h | h
  · exact Or.inl (not_ne_iff.mp (h.comp pA.posDef_iff_det_ne_zero.mpr))
  · exact Or.inr (not_ne_iff.mp (h.comp pB.posDef_iff_det_ne_zero.mpr))

end
end FirstContact
