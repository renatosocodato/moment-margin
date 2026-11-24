import AlternatingCorner
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Realization at a singular Hankel boundary

Given a finite positive representing measure on the closed unit interval, a
singular Hankel matrix of order n+1 and a positive definite localizing matrix
of order n force exactly n support points, all in the open interval.
-/

open Polynomial BigOperators Matrix

namespace BoundaryRealization

noncomputable section

/-- An order-m Hankel matrix of a sequence of increment moments. -/
def hankel (m : ℕ) (d : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => d (i.val + j.val)

/-- The moment matrix for the weight x(1−x). -/
def localizing (n : ℕ) (d : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  hankel n fun k => d (k + 1) - d (k + 2)

/-- A finite support set lists each distinct atom once. -/
def atomicMoment (S : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ x ∈ S, w x * x ^ k

/-- The Hankel quadratic form is the weighted sum of squared polynomial values. -/
theorem atomic_quadratic (m : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) (v : Fin m → ℝ) :
    v ⬝ᵥ (hankel m (atomicMoment S w) *ᵥ v) =
      ∑ x ∈ S, w x * ((ofFn m v).eval x) ^ 2 := by
  classical
  have ev (x : ℝ) : (ofFn m v).eval x = ∑ i, v i * x ^ i.val := by
    simp [ofFn_eq_sum_monomial, eval_finsetSum]
  simp only [dotProduct, mulVec, hankel, atomicMoment, pow_add, ev, pow_two]
  calc
    _ = ∑ i, ∑ j, ∑ x ∈ S, w x * (v i * x ^ i.val) * (v j * x ^ j.val) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]

/-- Singularity supplies a nonzero kernel polynomial that vanishes on every atom. -/
theorem singular_annihilator {n : ℕ} (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ S, 0 < w x)
    (hH : (hankel (n + 1) (atomicMoment S w)).det = 0) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ ∀ x ∈ S, p.eval x = 0 := by
  classical
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hH
  refine ⟨ofFn (n + 1) v, ?_, Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) v), ?_⟩
  · intro heq
    apply hv
    apply injective_ofFn (n + 1)
    simpa using heq
  · have zeroSum := (atomic_quadratic (n + 1) S w v).symm
    rw [hker, dotProduct_zero] at zeroSum
    intro x hx
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a ha => mul_nonneg (hw a ha).le (sq_nonneg _))).mp zeroSum x hx
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
      ((mul_eq_zero.mp hz).resolve_left (hw x hx).ne')

/-- A positive localizing matrix requires at least n interior support points. -/
theorem interior_count_ge {n : ℕ} (S : Finset ℝ) (w : ℝ → ℝ)
    (hS : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1)
    (hK : (hankel n (atomicMoment S (fun x => w x * x * (1 - x)))).PosDef) :
    n ≤ (S.filter (fun x => x ∈ Set.Ioo (0 : ℝ) 1)).card := by
  classical
  let T := S.filter (fun x => x ∈ Set.Ioo (0 : ℝ) 1)
  let p : ℝ[X] := ∏ x ∈ T, (X - C x)
  by_contra! hsmall
  have hdeg : p.natDegree < n := by
    simpa only [p, natDegree_finsetProd_X_sub_C_eq_card] using hsmall
  have hp : p ≠ 0 := (monic_prod_X_sub_C id T).ne_zero
  have hpoly := ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
  have hv : toFn n p ≠ 0 := by
    intro hv
    apply hp
    simpa [hv] using hpoly.symm
  have hpos := hK.dotProduct_mulVec_pos hv
  simp only [star_trivial, atomic_quadratic, hpoly] at hpos
  have hz : ∑ x ∈ S, w x * x * (1 - x) * (p.eval x)^2 = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hi : x ∈ Set.Ioo (0 : ℝ) 1
    · have hmem : x ∈ T := Finset.mem_filter.mpr ⟨hx, hi⟩
      have hroot : p.eval x = 0 := by
        simp only [p, eval_prod, eval_sub, eval_X, eval_C]
        exact Finset.prod_eq_zero hmem (sub_self x)
      simp [hroot]
    · obtain ⟨hx0, hx1⟩ := hS x hx
      have hend : x = 0 ∨ x = 1 := by
        by_contra! h
        exact hi ⟨lt_of_le_of_ne hx0 (Ne.symm h.1), lt_of_le_of_ne hx1 h.2⟩
      rcases hend with rfl | rfl <;> simp
  exact (ne_of_gt hpos) hz

/-- Localization multiplies each atomic weight by x(1−x). -/
theorem localizing_eq_atomic {n : ℕ} (d : ℕ → ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (hrep : ∀ k ≤ 2*n, d k = atomicMoment S w k) :
    localizing n d = hankel n (atomicMoment S fun x => w x * x * (1 - x)) := by
  ext i j
  change d (i.val + j.val + 1) - d (i.val + j.val + 2) = _
  rw [hrep _ (by have := i.isLt; have := j.isLt; omega),
      hrep _ (by have := i.isLt; have := j.isLt; omega)]
  simp only [atomicMoment, hankel, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Only the given moments of degrees zero through 2n enter the conclusion. -/
theorem boundary_support {n : ℕ} (d : ℕ → ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ S, 0 < w x) (hS : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1)
    (hrep : ∀ k ≤ 2 * n, d k = atomicMoment S w k)
    (hH : (hankel (n+1) d).det = 0) (hK : (localizing n d).PosDef) :
    S.card = n ∧ ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have HH : hankel (n+1) d = hankel (n+1) (atomicMoment S w) := by
    ext i j
    exact hrep _ (by have := i.isLt; have := j.isLt; omega)
  have KK := localizing_eq_atomic d S w hrep
  rw [HH] at hH
  rw [KK] at hK
  obtain ⟨p, hp, hd, hz⟩ := singular_annihilator S w hw hH
  have hupper : S.card ≤ n := by
    have hsub : S ⊆ p.roots.toFinset := by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz x hx))
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd))
  have hlower := interior_count_ge S w hS hK
  have hsub := Finset.filter_subset (fun x => x ∈ Set.Ioo (0 : ℝ) 1) S
  have heq := Finset.eq_of_subset_of_card_le hsub (hupper.trans hlower)
  refine ⟨Nat.le_antisymm hupper (hlower.trans (Finset.card_le_card hsub)), ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp (heq.symm ▸ hx)).2

/-- The positive and finite mode parameters recover the sampling node and mass. -/
theorem recover_mode {x w h : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hw : 0 < w)
    (hh : 0 < h) :
    0 < -Real.log x / h ∧ 0 < w / (1 - x) ∧
    Real.exp (-(-Real.log x / h) * h) = x ∧ (w / (1-x)) * (1-x) = w := by
  refine ⟨div_pos (neg_pos.mpr (Real.log_neg hx.1 hx.2)) hh, div_pos hw (sub_pos.mpr hx.2),
    ?_, div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne'⟩
  rw [neg_div, neg_neg, div_mul_cancel₀ _ hh.ne', Real.exp_log hx.1]

/-- Telescoping the represented increments recovers each reading as a sum of
positive-amplitude exponential saturations at the original sampling times. -/
theorem realize_readings {L : ℕ} (z : ℕ → ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    {h : ℝ} (hh : 0 < h) (hz : z 0 = 0)
    (hS : ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1)
    (hrep : ∀ k < L, z (k + 1) - z k = atomicMoment S w k) :
    ∀ j ≤ L, z j = ∑ x ∈ S, (w x / (1 - x)) *
      (1 - Real.exp (-(-Real.log x / h) * (j * h))) := by
  classical
  intro j hj
  have hsum : z j = ∑ k ∈ Finset.range j, atomicMoment S w k := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), ← hrep j (by omega)]
      ring
  rw [hsum]
  unfold atomicMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx0, hx1⟩ := hS x hx
  have hexp : Real.exp (-(-Real.log x / h) * (j * h)) = x ^ j := by
    have harg : -(-Real.log x / h) * (j * h) = j * Real.log x := by
      field_simp
    rw [harg, Real.exp_nat_mul, Real.exp_log hx0]
  rw [hexp, ← geom_sum_mul_neg x j, ← Finset.mul_sum]
  field_simp [(sub_pos.mpr hx1).ne']

/-- The singular boundary reading has an exact n-mode realization, with distinct
positive finite rates and positive amplitudes. A prescribed final reading is
recovered by the same identity at j = 2n+1. -/
theorem boundary_realization {n : ℕ} (z : ℕ → ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    {h : ℝ} (hh : 0 < h) (hz : z 0 = 0)
    (hw : ∀ x ∈ S, 0 < w x) (hS : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1)
    (hrep : ∀ k ≤ 2 * n, z (k + 1) - z k = atomicMoment S w k)
    (hH : (hankel (n+1) (fun k => z (k+1) - z k)).det = 0)
    (hK : (localizing n (fun k => z (k+1) - z k)).PosDef) :
    S.card = n ∧
    (∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < -Real.log x / h ∧ 0 < w x / (1-x)) ∧
    Set.InjOn (fun x => -Real.log x / h) (S : Set ℝ) ∧
    ∀ j ≤ 2*n+1, z j = ∑ x ∈ S, (w x / (1 - x)) *
      (1 - Real.exp (-(-Real.log x / h) * (j * h))) := by
  obtain ⟨hc, hi⟩ := boundary_support _ S w hw hS hrep hH hK
  have hmode (x : ℝ) (hx : x ∈ S) := recover_mode (hi x hx) (hw x hx) hh
  refine ⟨hc, fun x hx => ⟨hi x hx, (hmode x hx).1, (hmode x hx).2.1⟩, ?_,
    realize_readings z S w hh hz hi (fun k hk => hrep k (by omega))⟩
  intro x hx y hy heq
  calc
    x = Real.exp (-(-Real.log x / h) * h) := (hmode x hx).2.2.1.symm
    _ = y := by
      change -Real.log x / h = -Real.log y / h at heq
      rw [heq, (hmode y hy).2.2.1]

/-- Restriction to the open interval preserves every localized moment because
the endpoint multipliers vanish. -/
theorem localized_moment_restrict (S : Finset ℝ) (w : ℝ → ℝ)
    (hS : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) :
    atomicMoment S (fun x => w x * x * (1-x)) =
      atomicMoment (S.filter (fun x => x ∈ Set.Ioo (0 : ℝ) 1)) (fun x => w x * x * (1-x)) := by
  classical
  funext k
  unfold atomicMoment
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hout
  have hi : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => hout (Finset.mem_filter.mpr ⟨hx, h⟩)
  obtain ⟨hx0, hx1⟩ := hS x hx
  have hend : x = 0 ∨ x = 1 := by
    by_contra! h
    exact hi ⟨lt_of_le_of_ne hx0 (Ne.symm h.1), lt_of_le_of_ne hx1 h.2⟩
  rcases hend with rfl | rfl <;> simp

/-- Singular localization of order m+1 allows at most m distinct interior atoms. -/
theorem singular_localizing_count {m : ℕ} (d : ℕ → ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ S, 0 < w x) (hS : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1)
    (hrep : ∀ k ≤ 2*(m+1), d k = atomicMoment S w k)
    (hdet : (localizing (m+1) d).det = 0) :
    (S.filter (fun x => x ∈ Set.Ioo (0 : ℝ) 1)).card ≤ m := by
  classical
  rw [localizing_eq_atomic d S w hrep, localized_moment_restrict S w hS] at hdet
  obtain ⟨p, hp, hd, hz⟩ := singular_annihilator _ _ (fun x hx => by
    obtain ⟨hxS, hx0, hx1⟩ := Finset.mem_filter.mp hx
    exact mul_pos (mul_pos (hw x hxS) hx0) (sub_pos.mpr hx1)) hdet
  have hsub : S.filter (fun x => x ∈ Set.Ioo (0 : ℝ) 1) ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz x hx))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd))

/-- Interior nodes can be padded by the interior root 1/2 to the required degree. -/
theorem padded_nodes {m : ℕ} (S : Finset ℝ)
    (hc : (S.filter (fun x => x ∈ Set.Ioo (0 : ℝ) 1)).card ≤ m) :
    ∃ roots : List ℝ, roots.length = m ∧ (∀ x ∈ roots, x ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 → x ∈ roots := by
  classical
  let T := S.filter (fun x => x ∈ Set.Ioo (0 : ℝ) 1)
  refine ⟨T.toList ++ List.replicate (m-T.card) (1/2 : ℝ), ?_, ?_, ?_⟩
  · simp only [List.length_append, Finset.length_toList, List.length_replicate]
    change T.card ≤ m at hc
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      constructor <;> norm_num
  · intro x hx hi
    exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx, hi⟩))

private theorem nodal_facts (roots : List ℝ) (hr : ∀ x ∈ roots, 0 ≤ x) :
    (AlternatingCorner.nodePolynomial roots).Monic ∧
    (AlternatingCorner.nodePolynomial roots).natDegree = roots.length ∧
    1 ≤ ((AlternatingCorner.nodePolynomial roots).eval (-1))^2 ∧
    ∀ x ∈ roots, (AlternatingCorner.nodePolynomial roots).eval x = 0 := by
  induction roots with
  | nil => simp [AlternatingCorner.nodePolynomial]
  | cons a roots ih =>
    obtain ⟨hm, hd, hv, hz⟩ := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    have ha := hr a List.mem_cons_self
    have hfac : 1 ≤ (-1 - a)^2 := by nlinarith [sq_nonneg a]
    change ((X-C a) * AlternatingCorner.nodePolynomial roots).Monic ∧ _
    refine ⟨(monic_X_sub_C a).mul hm, ?_, ?_, ?_⟩
    · change ((X-C a) * AlternatingCorner.nodePolynomial roots).natDegree = roots.length+1
      rw [natDegree_mul (monic_X_sub_C a).ne_zero hm.ne_zero, natDegree_X_sub_C, hd, Nat.add_comm]
    · change 1 ≤ (((X-C a) * AlternatingCorner.nodePolynomial roots).eval (-1))^2
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_pow]
      exact one_le_mul_of_one_le_of_one_le hfac hv
    · intro x hx
      change ((X-C a) * AlternatingCorner.nodePolynomial roots).eval x = 0
      rcases List.mem_cons.mp hx with rfl | h
      · simp
      · simp [hz x h]

/-- Slopes of the successive increments on the fixed-endpoint alternating ray. -/
def incrementSlope (n k : ℕ) : ℝ :=
  if k = 0 ∨ k = 2*n then -1 else 2 * (-1)^(k+1)

/-- The free reading j has signed slope (−1)^j while both endpoints are fixed. -/
def fixedEndpointSlope (n j : ℕ) : ℝ :=
  if j = 0 ∨ j = 2*n+1 then 0 else (-1)^j

theorem incrementSlope_from_readings {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2*n) :
    fixedEndpointSlope n (k+1) - fixedEndpointSlope n k = incrementSlope n k := by
  by_cases h0 : k = 0
  · subst k
    simp [fixedEndpointSlope, incrementSlope, hn.ne']
  · by_cases htop : k = 2*n
    · subst k
      simp [fixedEndpointSlope, incrementSlope, h0, (even_two_mul n).neg_one_pow]
    · have h2 : k ≠ 2*n+1 := by omega
      simp [fixedEndpointSlope, incrementSlope, h0, htop, h2, pow_succ]
      ring

/-- The finite reading vector used in the box lemma induces precisely the
increment ray used in the localizing-matrix calculation. -/
theorem corner_increment {n : ℕ} (hn : 0 < n) (first last : ℝ)
    (u : Fin (2*n) → ℝ) (r : ℝ) (i : Fin (2*n+1)) :
    let z := AlternatingCorner.withEndpoints first last (AlternatingCorner.corner u r)
    let c := AlternatingCorner.withEndpoints first last u
    z i.succ - z i.castSucc = c i.succ - c i.castSucc + r * incrementSlope n i.val := by
  let z := AlternatingCorner.withEndpoints first last (AlternatingCorner.corner u r)
  let c := AlternatingCorner.withEndpoints first last u
  have hval (j : Fin (2*n+2)) : z j = c j + r * fixedEndpointSlope n j.val := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [z, c, AlternatingCorner.withEndpoints, fixedEndpointSlope]
    · refine Fin.lastCases ?_ (fun l => ?_) k
      · simp [z, c, AlternatingCorner.withEndpoints, fixedEndpointSlope]
      · have hlt : l.val ≠ n*2 := by have := l.isLt; omega
        simp [z, c, AlternatingCorner.withEndpoints, AlternatingCorner.corner, fixedEndpointSlope, hlt,
          mul_comm]
  change z i.succ - z i.castSucc = c i.succ - c i.castSucc + r * incrementSlope n i.val
  rw [hval, hval, ← incrementSlope_from_readings hn (Nat.le_of_lt_succ i.isLt)]
  simp only [Fin.val_succ, Fin.val_castSucc]
  ring

/-- The localized slope equals a signed rank-one moment matrix minus its
last-coordinate correction. Here the order is m+1, so the last index is m. -/
theorem localizing_slope (m : ℕ) :
    localizing (m+1) (incrementSlope (m+1)) =
      hankel (m+1) (atomicMoment {-1} (fun _ => 4)) -
        Matrix.single (Fin.last m) (Fin.last m) 1 := by
  classical
  ext i j
  let k := i.val + j.val
  have hk : k ≤ 2*m := by dsimp [k]; have := i.isLt; have := j.isLt; omega
  have hf : ¬ (k+1 = 0 ∨ k+1 = 2*(m+1)) := by omega
  have hlast : Fin.last m = i ∧ Fin.last m = j ↔ k = 2*m := by
    simp only [Fin.ext_iff, Fin.val_last, k]
    have := i.isLt
    have := j.isLt
    omega
  change incrementSlope (m+1) (k+1) - incrementSlope (m+1) (k+2) =
    atomicMoment {-1} (fun _ => 4) k -
      Matrix.single (Fin.last m) (Fin.last m) 1 i j
  simp only [atomicMoment, Finset.sum_singleton, Matrix.single_apply, hlast]
  by_cases ht : k = 2*m
  · have hs : k+2 = 2*(m+1) := by omega
    have he : (-1 : ℝ)^k = 1 := ht ▸ (even_two_mul m).neg_one_pow
    have htop : k+2 = 0 ∨ k+2 = 2*(m+1) := Or.inr hs
    simp only [incrementSlope, if_neg hf, if_pos htop, if_pos ht, pow_succ, he]
    norm_num
  · have hs : ¬ (k+2 = 0 ∨ k+2 = 2*(m+1)) := by omega
    simp only [incrementSlope, hf, hs, ht, if_false, pow_succ]
    ring

/-- The derivative of the localized quadratic form is determined by the
polynomial at −1 and its last coefficient. -/
theorem localizing_quadratic_slope (m : ℕ) (v : Fin (m+1) → ℝ) :
    v ⬝ᵥ (localizing (m+1) (incrementSlope (m+1)) *ᵥ v) =
      4 * ((ofFn (m+1) v).eval (-1))^2 - (v (Fin.last m))^2 := by
  rw [localizing_slope, sub_mulVec, dotProduct_sub, atomic_quadratic, Finset.sum_singleton,
    Matrix.single_mulVec_eq, one_mul, dotProduct_smul, dotProduct_single_one]
  simp [pow_two]

/-- A monic polynomial padded to degree m with nonnegative roots has localized
quadratic slope at least three. -/
theorem padded_localizing_slope_ge (roots : List ℝ) (hr : ∀ x ∈ roots, 0 ≤ x) :
    let v := toFn (roots.length+1) (AlternatingCorner.nodePolynomial roots)
    3 ≤ v ⬝ᵥ (localizing (roots.length+1) (incrementSlope (roots.length+1)) *ᵥ v) := by
  obtain ⟨hm, hd, he, _⟩ := nodal_facts roots hr
  dsimp only
  rw [localizing_quadratic_slope, ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)]
  have hlast : (toFn (roots.length+1) (AlternatingCorner.nodePolynomial roots)) (Fin.last _) = 1 := by
    change (AlternatingCorner.nodePolynomial roots).coeff roots.length = 1
    rw [← hd, hm.coeff_natDegree]
  rw [hlast]
  linarith

/-- A feasible finite positive representation on the alternating increment ray
cannot have singular K. The centre needs only positive definiteness of K. -/
theorem localizing_nonsingular_on_ray {m : ℕ} (u d : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hRay : ∀ k ≤ 2*(m+1), d k = u k + r * incrementSlope (m+1) k)
    (hcentre : (localizing (m+1) u).PosDef)
    (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ S, 0 < w x) (hS : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1)
    (hrep : ∀ k ≤ 2*(m+1), d k = atomicMoment S w k) :
    (localizing (m+1) d).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨roots, hlen, hi, hcover⟩ :=
    padded_nodes S (singular_localizing_count d S w hw hS hrep hdet)
  let p := AlternatingCorner.nodePolynomial roots
  let v := toFn (m+1) p
  obtain ⟨hm, hd, _, hz⟩ := nodal_facts roots (fun x hx => (hi x hx).1.le)
  have hpoly : ofFn (m+1) v = p := ofFn_comp_toFn_eq_id_of_natDegree_lt (by
    change (AlternatingCorner.nodePolynomial roots).natDegree < m+1
    omega)
  have hne : v ≠ 0 := by
    intro hzero
    apply hm.ne_zero
    simpa [hzero, p] using hpoly.symm
  have hpositive : 0 < v ⬝ᵥ (localizing (m+1) u *ᵥ v) := by
    simpa only [star_trivial] using hcentre.dotProduct_mulVec_pos hne
  have hslope := padded_localizing_slope_ge roots (fun x hx => (hi x hx).1.le)
  have hslope' : 3 ≤ v ⬝ᵥ (localizing (m+1) (incrementSlope (m+1)) *ᵥ v) := by
    subst m
    exact hslope
  have haff : localizing (m+1) d = localizing (m+1) u +
      r • localizing (m+1) (incrementSlope (m+1)) := by
    ext i j
    change d (i.val+j.val+1) - d (i.val+j.val+2) =
      (u _ - u _) + r * (incrementSlope _ _ - incrementSlope _ _)
    rw [hRay _ (by have := i.isLt; have := j.isLt; omega),
      hRay _ (by have := i.isLt; have := j.isLt; omega)]
    ring
  have hnull : v ⬝ᵥ (localizing (m+1) d *ᵥ v) = 0 := by
    rw [localizing_eq_atomic d S w hrep, localized_moment_restrict S w hS,
      atomic_quadratic, hpoly]
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨hxS, hxI⟩ := Finset.mem_filter.mp hx
    simp [p, hz x (hcover x hxS hxI)]
  rw [haff, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at hnull
  have hs : 0 ≤ v ⬝ᵥ (localizing (m+1) (incrementSlope (m+1)) *ᵥ v) := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 3) hslope'
  linarith [mul_nonneg hr hs]

#print axioms boundary_support
#print axioms recover_mode
#print axioms realize_readings
#print axioms boundary_realization
#print axioms singular_localizing_count
#print axioms corner_increment
#print axioms localizing_nonsingular_on_ray

end

end BoundaryRealization
