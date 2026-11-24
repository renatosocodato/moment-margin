import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Rational part of the five-reading Caputo certificate

The hypotheses are the five outward-rounded enclosures for
`m_j = exp(j) erfc(sqrt(j))` in Section 4. The proof applies to every real
tuple in that box. It does not assume values of the normalized increments,
the determinants, or the localizing minors.
-/

namespace CaputoRational

/-- Five successive moments, or five successive increments, in time order. -/
structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

/-- The five analytic inputs, in units of 10⁻¹⁵. The upper endpoint
of each interval is one unit above the displayed lower endpoint. -/
def momentLower : Five ℕ :=
  ⟨427583576155807, 336204002446341, 287341249533456,
   255395676310505, 232326294376465⟩

def momentIn (n : ℕ) (x : ℝ) : Prop :=
  ((n : ℚ) / 1000000000000000 : ℚ) ≤ x ∧
    x ≤ (((n + 1 : ℕ) : ℚ) / 1000000000000000 : ℚ)

def MomentBox (m : Five ℝ) : Prop :=
  momentIn momentLower.a m.a ∧ momentIn momentLower.b m.b ∧
  momentIn momentLower.c m.c ∧ momentIn momentLower.d m.d ∧
  momentIn momentLower.e m.e

def rMinus : ℚ := 4750784160 / 10000000000000
def rPlus : ℚ := 4750784161 / 10000000000000

/-- Normalized readings have fixed endpoints 0 and 1. -/
noncomputable def normalizedIncrements (m : Five ℝ) : Five ℝ :=
  let read (v : ℝ) := (1 - v) / (1 - m.e)
  ⟨read m.a, read m.b - read m.a, read m.c - read m.b,
    read m.d - read m.c, 1 - read m.d⟩

/-- Alternating displacements of the four free readings give these five
increment displacements. -/
def cornerIncrements {α} [Add α] [Sub α] (v : Five α) (r : α) : Five α :=
  ⟨v.a - r, v.b + (r + r), v.c - (r + r), v.d + (r + r), v.e - r⟩

/-- Determinant of the symmetric 3 by 3 Hankel matrix of five increments. -/
def hankelDet {α} [Add α] [Sub α] [Mul α] (v : Five α) : α :=
  v.a*v.c*v.e + v.b*v.d*v.c + v.c*v.b*v.d -
    v.c*v.c*v.c - v.b*v.b*v.e - v.a*v.d*v.d

def minor {α} [Sub α] [Mul α] (a b c : α) : α := a*c - b*b

private structure Enclosed where
  val : ℝ
  lo : ℚ
  hi : ℚ
  lower : (lo : ℝ) ≤ val
  upper : val ≤ (hi : ℝ)

private def exactValue (q : ℚ) : Enclosed := ⟨q, q, q, le_rfl, le_rfl⟩

private def ofMoment {x : ℝ} {n : ℕ} (h : momentIn n x) : Enclosed :=
  ⟨x, _, _, h.1, h.2⟩

private noncomputable instance addEnclosed : Add Enclosed where
  add x y := ⟨x.val + y.val, x.lo + y.lo, x.hi + y.hi,
    by simpa using add_le_add x.lower y.lower,
    by simpa using add_le_add x.upper y.upper⟩

private noncomputable instance subEnclosed : Sub Enclosed where
  sub x y := ⟨x.val - y.val, x.lo - y.hi, x.hi - y.lo,
    by simpa using sub_le_sub x.lower y.upper,
    by simpa using sub_le_sub x.upper y.lower⟩

private theorem scaleBounds {a x b q L U : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (ha : L ≤ a*q ∧ a*q ≤ U) (hb : L ≤ b*q ∧ b*q ≤ U) :
    L ≤ x*q ∧ x*q ≤ U := by
  rcases le_total 0 q with h | h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans ha.2⟩

private noncomputable instance mulEnclosed : Mul Enclosed where
  mul x y := by
    let p := x.lo*y.lo
    let q := x.lo*y.hi
    let s := x.hi*y.lo
    let t := x.hi*y.hi
    let L := min (min p q) (min s t)
    let U := max (max p q) (max s t)
    have hp : L ≤ p ∧ p ≤ U :=
      ⟨(min_le_left ..).trans (min_le_left ..), (le_max_left ..).trans (le_max_left ..)⟩
    have hq : L ≤ q ∧ q ≤ U :=
      ⟨(min_le_left ..).trans (min_le_right ..), (le_max_right ..).trans (le_max_left ..)⟩
    have hs : L ≤ s ∧ s ≤ U :=
      ⟨(min_le_right ..).trans (min_le_left ..), (le_max_left ..).trans (le_max_right ..)⟩
    have ht : L ≤ t ∧ t ≤ U :=
      ⟨(min_le_right ..).trans (min_le_right ..), (le_max_right ..).trans (le_max_right ..)⟩
    have atLo : (L : ℝ) ≤ y.val*x.lo ∧ y.val*x.lo ≤ (U : ℝ) := by
      apply scaleBounds ⟨y.lower, y.upper⟩
      · rw [mul_comm]; exact_mod_cast hp
      · rw [mul_comm]; exact_mod_cast hq
    have atHi : (L : ℝ) ≤ y.val*x.hi ∧ y.val*x.hi ≤ (U : ℝ) := by
      apply scaleBounds ⟨y.lower, y.upper⟩
      · rw [mul_comm]; exact_mod_cast hs
      · rw [mul_comm]; exact_mod_cast ht
    have h := scaleBounds ⟨x.lower, x.upper⟩
      (mul_comm y.val (x.lo : ℝ) ▸ atLo) (mul_comm y.val (x.hi : ℝ) ▸ atHi)
    exact ⟨x.val*y.val, L, U, h.1, h.2⟩

private noncomputable def reciprocal (x : Enclosed) (h : 0 < x.lo) : Enclosed := by
  have hl : (0 : ℝ) < x.lo := by exact_mod_cast h
  exact ⟨1 / x.val, 1 / x.hi, 1 / x.lo,
    by simpa using one_div_le_one_div_of_le (hl.trans_le x.lower) x.upper,
    by simpa using one_div_le_one_div_of_le hl x.lower⟩

private noncomputable def trackIncrements (m : Five ℝ) (h : MomentBox m) : Five Enclosed :=
  let one := exactValue 1
  let denom := one - ofMoment h.2.2.2.2
  let inv := reciprocal denom (by
    change (0 : ℚ) < 1 - 232326294376466 / 1000000000000000
    norm_num)
  let read (x : Enclosed) := (one - x) * inv
  let u := read (ofMoment h.1)
  let v := read (ofMoment h.2.1)
  let w := read (ofMoment h.2.2.1)
  let z := read (ofMoment h.2.2.2.1)
  ⟨u, v-u, w-v, z-w, one-z⟩


private def values (v : Five Enclosed) : Five ℝ :=
  ⟨v.a.val, v.b.val, v.c.val, v.d.val, v.e.val⟩

private lemma val_sub (x y : Enclosed) : (x-y).val = x.val-y.val := rfl
private lemma val_mul (x y : Enclosed) : (x*y).val = x.val*y.val := rfl

private theorem values_track (m : Five ℝ) (h : MomentBox m) :
    values (trackIncrements m h) = normalizedIncrements m := by
  simp [values, trackIncrements, normalizedIncrements, val_sub, val_mul,
    exactValue, reciprocal, ofMoment, div_eq_mul_inv]

private theorem lowerStrict (z : Enclosed) {q : ℚ} (h : q < z.lo) :
    (q : ℝ) < z.val := (by exact_mod_cast h : (q : ℝ) < (z.lo : ℝ)) |>.trans_le z.lower

private theorem upperStrict (z : Enclosed) {q : ℚ} (h : z.hi < q) :
    z.val < (q : ℝ) := z.upper.trans_lt (by exact_mod_cast h)

-- Only the rational projections are unfolded when checking the closed arithmetic.
private lemma lo_add (x y : Enclosed) : (x+y).lo = x.lo+y.lo := rfl
private lemma hi_add (x y : Enclosed) : (x+y).hi = x.hi+y.hi := rfl
private lemma lo_sub (x y : Enclosed) : (x-y).lo = x.lo-y.hi := rfl
private lemma hi_sub (x y : Enclosed) : (x-y).hi = x.hi-y.lo := rfl
private lemma lo_mul (x y : Enclosed) :
    (x*y).lo = min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi)) := rfl
private lemma hi_mul (x y : Enclosed) :
    (x*y).hi = max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi)) := rfl

private def rLeft : Enclosed := exactValue rMinus
private def rRight : Enclosed := exactValue rPlus
private def rRange (r : ℝ) (h : (rMinus : ℝ) ≤ r ∧ r ≤ (rPlus : ℝ)) :
    Enclosed := ⟨r, rMinus, rPlus, h.1, h.2⟩

local macro "check_box" : tactic => `(tactic|
  (simp only [hankelDet, minor, cornerIncrements, trackIncrements, rRange,
     rLeft, rRight, lo_add, hi_add, lo_sub, hi_sub, lo_mul, hi_mul,
     reciprocal, exactValue, ofMoment, momentLower]
   decide +kernel))

/-- The unperturbed Hankel matrix has strictly positive leading minors. -/
theorem target_leading_minors (m : Five ℝ) (h : MomentBox m) :
    let d := normalizedIncrements m
    0 < d.a ∧ 0 < minor d.a d.b d.c ∧ 0 < hankelDet d := by
  dsimp only
  rw [← values_track m h]
  let v := trackIncrements m h
  change 0 < v.a.val ∧ 0 < (minor v.a v.b v.c).val ∧ 0 < (hankelDet v).val
  refine ⟨?_, ?_, ?_⟩
  all_goals apply lt_of_le_of_lt (le_of_eq (Rat.cast_zero (α := ℝ)).symm)
  all_goals apply lowerStrict; dsimp only [v]; check_box


/-- Quantitative signs at the two rational bracket endpoints. -/
theorem determinant_at_bracket_ends (m : Five ℝ) (h : MomentBox m) :
    let v := normalizedIncrements m
    (963 / 100000000000000000 : ℝ) < hankelDet (cornerIncrements v (rMinus : ℝ)) ∧
    hankelDet (cornerIncrements v (rPlus : ℝ)) < (-688 / 100000000000000000 : ℝ) := by
  dsimp only
  rw [← values_track m h]
  let v := trackIncrements m h
  constructor
  · change (963 / 100000000000000000 : ℝ) < (hankelDet (cornerIncrements v rLeft)).val
    have hLo := lowerStrict (hankelDet (cornerIncrements v rLeft))
        (q := 963 / 100000000000000000) (by dsimp only [v]; check_box)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hLo
  · change (hankelDet (cornerIncrements v rRight)).val < (-688 / 100000000000000000 : ℝ)
    have hHi := upperStrict (hankelDet (cornerIncrements v rRight))
        (q := -688 / 100000000000000000) (by dsimp only [v]; check_box)
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using hHi

/-- Both 2 by 2 localizing matrices have positive leading minors for every
real radius in the closed bracket. -/
theorem localizing_leading_minors (m : Five ℝ) (h : MomentBox m) (r : ℝ)
    (hr : (rMinus : ℝ) ≤ r ∧ r ≤ (rPlus : ℝ)) :
    let v := cornerIncrements (normalizedIncrements m) r
    0 < v.b ∧ 0 < minor v.b v.c v.d ∧
    0 < v.a - v.b ∧ 0 < minor (v.a-v.b) (v.b-v.c) (v.c-v.d) := by
  dsimp only
  rw [← values_track m h]
  let v := cornerIncrements (trackIncrements m h) (rRange r hr)
  change 0 < v.b.val ∧ 0 < (minor v.b v.c v.d).val ∧
    0 < (v.a-v.b).val ∧ 0 < (minor (v.a-v.b) (v.b-v.c) (v.c-v.d)).val
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals apply lt_of_le_of_lt (le_of_eq (Rat.cast_zero (α := ℝ)).symm)
  all_goals apply lowerStrict; dsimp only [v]; check_box

/-- Passage from a distance inside the open determinant bracket to the
two-sided error radius used in the manuscript. -/
theorem half_distance_bracket {r : ℝ} (h : (rMinus : ℝ) < r ∧ r < (rPlus : ℝ)) :
    (2375392080 / 10000000000000 : ℝ) < r/2 ∧
    r/2 < (23753920805 / 100000000000000 : ℝ) := by
  rcases h with ⟨h₁, h₂⟩
  constructor
  · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ = (rMinus : ℝ) := by norm_num [rMinus]
      _ < r := h₁
  · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      r < (rPlus : ℝ) := h₂
      _ = _ := by norm_num [rPlus]

#print axioms target_leading_minors
#print axioms determinant_at_bracket_ends
#print axioms localizing_leading_minors
#print axioms half_distance_bracket

end CaputoRational
