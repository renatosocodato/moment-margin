import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Degree-controlled polynomial certificates on the closed unit interval.
These algebraic closure results are ingredients of the Markov–Lukács argument. -/

open Polynomial

namespace IntervalCertificates

noncomputable section

def intervalWeight : ℝ[X] := X * (1 - X)

def EvenCert (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ a b : ℝ[X], a.natDegree ≤ n ∧ (b = 0 ∨ b.natDegree + 1 ≤ n) ∧
    p = a ^ 2 + intervalWeight * b ^ 2

def OddCert (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ a b : ℝ[X], a.natDegree ≤ n ∧ b.natDegree ≤ n ∧
    p = X * a ^ 2 + (1 - X) * b ^ 2

private theorem natDegree_sub_one_X : (1 - X : ℝ[X]).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  simp

private theorem natDegree_weight : intervalWeight.natDegree ≤ 2 := by
  unfold intervalWeight
  have h := (Polynomial.natDegree_mul_le : (X * (1 - X) : ℝ[X]).natDegree ≤ X.natDegree + (1 - X : ℝ[X]).natDegree)
  rw [natDegree_X] at h
  exact h.trans (Nat.add_le_add_left natDegree_sub_one_X 1)

private theorem deg_mul {p q : ℝ[X]} {k l : ℕ}
    (h : p.natDegree ≤ k) (g : q.natDegree ≤ l) : (p * q).natDegree ≤ k + l :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add h g)

private theorem deg_add {p q : ℝ[X]} {k : ℕ}
    (h : p.natDegree ≤ k) (g : q.natDegree ≤ k) : (p + q).natDegree ≤ k :=
  (Polynomial.natDegree_add_le _ _).trans (max_le h g)

private theorem deg_sub {p q : ℝ[X]} {k : ℕ}
    (h : p.natDegree ≤ k) (g : q.natDegree ≤ k) : (p - q).natDegree ≤ k :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le h g)

/-- Multiplying two even certificates adds their degree budgets. -/
theorem even_mul_even {m n : ℕ} {p q : ℝ[X]} (hp : EvenCert m p) (hq : EvenCert n q) :
    EvenCert (m+n) (p*q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  refine ⟨a*c - intervalWeight*b*d, a*d + b*c, deg_sub (deg_mul ha hc) ?_, ?_, ?_⟩
  · rcases hb with rfl | hb
    · simp
    rcases hd with rfl | hd
    · simp
    exact (deg_mul (deg_mul natDegree_weight (le_refl b.natDegree))
      (le_refl d.natDegree)).trans (by omega)
  · rcases hb with rfl | hb <;> rcases hd with rfl | hd
    · exact Or.inl (by simp)
    · right
      simpa using Nat.le_trans (Nat.succ_le_succ (deg_mul ha (le_refl d.natDegree)))
        (show m + d.natDegree + 1 ≤ m+n by omega)
    · right
      simpa using Nat.le_trans (Nat.succ_le_succ (deg_mul (le_refl b.natDegree) hc))
        (show b.natDegree + n + 1 ≤ m+n by omega)
    · right
      have h := deg_add
        ((deg_mul ha (le_refl d.natDegree)).trans (show m+d.natDegree ≤ m+n-1 by omega))
        ((deg_mul (le_refl b.natDegree) hc).trans (show b.natDegree+n ≤ m+n-1 by omega))
      omega
  · ring

/-- Multiplying an even and an odd certificate adds their degree budgets. -/
theorem even_mul_odd {m n : ℕ} {p q : ℝ[X]} (hp : EvenCert m p) (hq : OddCert n q) :
    OddCert (m+n) (p*q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  refine ⟨a*c - (1-X)*b*d, a*d + X*b*c, deg_sub (deg_mul ha hc) ?_,
    deg_add (deg_mul ha hd) ?_, ?_⟩
  · rcases hb with rfl | hb
    · simp
    exact (deg_mul (deg_mul natDegree_sub_one_X (le_refl b.natDegree)) hd).trans (by omega)
  · rcases hb with rfl | hb
    · simp
    exact (deg_mul (deg_mul (show (X : ℝ[X]).natDegree ≤ 1 by simp)
      (le_refl b.natDegree)) hc).trans (by omega)
  · unfold intervalWeight
    ring

/-- Two odd certificates multiply to an even certificate of degree at most 2(m+n+1). -/
theorem odd_mul_odd {m n : ℕ} {p q : ℝ[X]} (hp : OddCert m p) (hq : OddCert n q) :
    EvenCert (m+n+1) (p*q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  refine ⟨X*a*c - (1-X)*b*d, a*d + b*c, deg_sub ?_ ?_, Or.inr ?_, ?_⟩
  · exact (deg_mul (deg_mul (show (X : ℝ[X]).natDegree ≤ 1 by simp) ha) hc).trans (by omega)
  · exact (deg_mul (deg_mul natDegree_sub_one_X hb) hd).trans (by omega)
  · exact Nat.succ_le_succ (deg_add (deg_mul ha hd) (deg_mul hb hc))
  · unfold intervalWeight
    ring

/-- Degree elevation for a certificate with an odd degree budget. -/
theorem odd_to_even {n : ℕ} {p : ℝ[X]} (hp : OddCert n p) : EvenCert (n+1) p := by
  have one : OddCert 0 (1 : ℝ[X]) := ⟨1, 1, by simp, by simp, by ring⟩
  simpa using odd_mul_odd hp one


theorem even_mono {m n : ℕ} {p : ℝ[X]} (h : m ≤ n) (hp : EvenCert m p) :
    EvenCert n p := by
  obtain ⟨a, b, ha, hb, he⟩ := hp
  exact ⟨a, b, ha.trans h, hb.imp id (fun x => x.trans h), he⟩

theorem even_const {a : ℝ} (ha : 0 ≤ a) : EvenCert 0 (C a) := by
  refine ⟨C (Real.sqrt a), 0, by simp, Or.inl rfl, ?_⟩
  simp [← map_pow, Real.sq_sqrt ha]

theorem even_square {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    EvenCert n (p^2) := ⟨p, 0, h, Or.inl rfl, by simp⟩

theorem odd_left_factor {a : ℝ} (ha : a ≤ 0) : OddCert 0 (X - C a) := by
  refine ⟨C (Real.sqrt (1-a)), C (Real.sqrt (-a)), by simp, by simp, ?_⟩
  rw [← map_pow, ← map_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  simp only [map_sub, map_one, map_neg]
  ring

theorem odd_right_factor {a : ℝ} (ha : 1 ≤ a) : OddCert 0 (C a - X) := by
  refine ⟨C (Real.sqrt (a-1)), C (Real.sqrt a), by simp, by simp, ?_⟩
  rw [← map_pow, ← map_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  simp only [map_sub, map_one]
  ring

/-- The parity-indexed degree budget for interval certificates. -/
def DegreeCert (d : ℕ) (p : ℝ[X]) : Prop :=
  (∃ n, d = 2*n ∧ EvenCert n p) ∨ (∃ n, d = 2*n+1 ∧ OddCert n p)

theorem degreeCert_mul {m n : ℕ} {p q : ℝ[X]}
    (hp : DegreeCert m p) (hq : DegreeCert n q) : DegreeCert (m+n) (p*q) := by
  rcases hp with ⟨a, rfl, hp⟩ | ⟨a, rfl, hp⟩ <;>
    rcases hq with ⟨b, rfl, hq⟩ | ⟨b, rfl, hq⟩
  · exact Or.inl ⟨a+b, by omega, even_mul_even hp hq⟩
  · exact Or.inr ⟨a+b, by omega, even_mul_odd hp hq⟩
  · exact Or.inr ⟨b+a, by omega, mul_comm q p ▸ even_mul_odd hq hp⟩
  · exact Or.inl ⟨a+b+1, by omega, odd_mul_odd hp hq⟩

theorem degreeCert_to_even {d n : ℕ} {p : ℝ[X]} (h : d ≤ 2*n)
    (hp : DegreeCert d p) : EvenCert n p := by
  rcases hp with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
  · exact even_mono (by omega) hk
  · exact even_mono (by omega) (odd_to_even hk)

#print axioms even_mul_even
#print axioms even_mul_odd
#print axioms odd_mul_odd
#print axioms odd_to_even

end
end IntervalCertificates
