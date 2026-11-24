import IntervalCertificates
import IntervalFactors
import IntervalExternalFactors
import IntervalQuadratics
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The degree-bounded interval certificate, by real polynomial factorization. -/

open Polynomial Set IntervalCertificates

namespace MarkovLukacs

noncomputable section

private theorem no_root_irreducible_quadratic {p : ℝ[X]}
    (hm : p.Monic) (hi : Irreducible p) (hn : ¬ ∃ x : ℝ, p.IsRoot x) :
    p.natDegree = 2 := by
  have hb := hi.natDegree_le_two
  by_contra h
  have hle : p.natDegree ≤ 1 := by omega
  have hnz : p.natDegree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)).ne'
  have h1 : p.natDegree = 1 := by omega
  have hform := eq_X_add_C_of_natDegree_le_one hle
  have hc : p.coeff 1 = 1 := h1 ▸ hm.coeff_natDegree
  rw [hc, map_one, one_mul] at hform
  apply hn
  refine ⟨-p.coeff 0, ?_⟩
  change p.eval (-p.coeff 0) = 0
  rw [congrArg (Polynomial.eval (-p.coeff 0)) hform]
  simp

theorem interval_degree_certificate (p : ℝ[X]) (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    DegreeCert p.natDegree p := by
  classical
  induction hdegree : p.natDegree using Nat.strong_induction_on generalizing p with
  | h degree ih =>
    by_cases h0 : degree = 0
    · have hn : p.natDegree = 0 := hdegree.trans h0
      refine Or.inl ⟨0, by omega, ?_⟩
      have hform := eq_C_of_natDegree_eq_zero hn
      have hconst : 0 ≤ p.coeff 0 := by
        have h := hp 0 (by norm_num : (0 : ℝ) ∈ Icc 0 1)
        rw [congrArg (Polynomial.eval 0) hform, eval_C] at h
        exact h
      exact hform.symm ▸ even_const hconst
    · have hp0 : p ≠ 0 := by
        intro hz
        simp [hz] at hdegree
        omega
      by_cases hroot : ∃ a : ℝ, p.IsRoot a
      · obtain ⟨a, ha⟩ := hroot
        by_cases hleft : a ≤ 0
        · obtain ⟨q, he, hq, hdeg⟩ := IntervalExternalFactors.left_root_factor
            (by norm_num) hleft hp ha
          have hqdeg := hdeg hp0
          have hqc := ih q.natDegree (by omega) q hq rfl
          have hf : DegreeCert 1 (X - C a) := Or.inr ⟨0, rfl, odd_left_factor hleft⟩
          have h := degreeCert_mul hf hqc
          rw [show 1 + q.natDegree = degree by omega, ← he] at h
          exact h
        · by_cases hright : 1 ≤ a
          · obtain ⟨q, he, hq, hdeg⟩ := IntervalExternalFactors.right_root_factor
              (by norm_num) hright hp ha
            have hqdeg := hdeg hp0
            have hqc := ih q.natDegree (by omega) q hq rfl
            have hf : DegreeCert 1 (C a - X) := Or.inr ⟨0, rfl, odd_right_factor hright⟩
            have h := degreeCert_mul hf hqc
            rw [show 1 + q.natDegree = degree by omega, ← he] at h
            exact h
          · obtain ⟨q, he, hq⟩ := IntervalFactors.interior_root_square_factor
              ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩ hp ha
            have hqn : q ≠ 0 := by
              intro hz
              apply hp0
              simp [he,hz]
            have hqdeg : degree = 2+q.natDegree := by
              rw [← hdegree, he, natDegree_mul ((monic_X_sub_C a).pow 2).ne_zero hqn,
                (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]
            have hqc := ih q.natDegree (by omega) q hq rfl
            have hf : DegreeCert 2 ((X - C a)^2) :=
              Or.inl ⟨1, rfl, even_square (by simp)⟩
            simpa [← hqdeg, ← he] using degreeCert_mul hf hqc
      · have hnu := Polynomial.not_isUnit_of_natDegree_pos p (by omega)
        obtain ⟨f, hf⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hp0 hnu
        obtain ⟨hfi, hfm, hfd⟩ := (Polynomial.mem_normalizedFactors_iff hp0).mp hf
        obtain ⟨q, he⟩ := hfd
        have hfn : ¬ ∃ x : ℝ, f.IsRoot x := by
          rintro ⟨x, hx⟩
          apply hroot
          exact ⟨x, by simp [IsRoot, he, hx.eq_zero]⟩
        have hfdeg := no_root_irreducible_quadratic hfm hfi hfn
        have hqn : q ≠ 0 := by
          intro hz
          apply hp0
          simp [he,hz]
        have hqdeg : degree = 2+q.natDegree := by
          rw [← hdegree, he, natDegree_mul hfm.ne_zero hqn, hfdeg]
        have hq : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q.eval x := by
          intro x hx
          have hh := hp x hx
          rw [he, eval_mul] at hh
          exact nonneg_of_mul_nonneg_right hh
            (IntervalQuadratics.irreducible_quadratic_eval_pos hfm hfi hfdeg x)
        have hqc := ih q.natDegree (by omega) q hq rfl
        obtain ⟨a, b, ha, hb⟩ :=
          IntervalQuadratics.irreducible_quadratic_interval_square hfm hfi hfdeg
        have hfe : EvenCert 1 f := ⟨a,C b,ha,Or.inr (by simp),hb⟩
        have hf2 : DegreeCert 2 f := Or.inl ⟨1,rfl,hfe⟩
        simpa [← hqdeg, ← he] using degreeCert_mul hf2 hqc

/-- Even Markov–Lukács decomposition on the closed unit interval. -/
theorem interval_nonneg_certificate (p : ℝ[X]) {n : ℕ} (hd : p.natDegree ≤ 2*n)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval x) : EvenCert n p :=
  degreeCert_to_even hd (interval_degree_certificate p hp)

#print axioms interval_nonneg_certificate

end
end MarkovLukacs
