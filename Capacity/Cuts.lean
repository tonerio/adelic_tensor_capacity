module

public import Capacity.Definitions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Capacity

open Matrix

lemma separated (a b : ℤ) (h : |a - b| < 1) : a = b := by
  have hh := abs_lt.mp h
  omega

theorem grid_barrier (s a z m : ℤ) (q : ℕ)
    (h : |s*a - (z + s * 2^q * m)| < 1) : z = s * (a - 2^q * m) := by
  have hh := separated _ _ h
  rw [mul_sub, ← mul_assoc]
  omega

/-- At sub-grid Frobenius error every entry of the minor is fixed.
    No bound at all on the height of the divisible error is needed. -/
theorem shared_minor {ι : Type} [Fintype ι] [DecidableEq ι]
    (f q : ℕ) (hq : 0 < q) (Z M : Matrix ι ι ℤ)
    (h : ∀ i j, |(2:ℤ)^f * (1 : Matrix ι ι ℤ) i j -
       (Z i j + (2:ℤ)^f * 2^q * M i j)| < 1) : Z.det ≠ 0 := by
  let B : Matrix ι ι ℤ := 1 - (2:ℤ)^q • M
  have he : Z = (2:ℤ)^f • B := by
    ext i j
    exact grid_barrier _ _ _ _ q (h i j)
  let φ := Int.castRingHom (ZMod 2)
  have hb : B.map φ = 1 := by
    ext i j
    have h2 : φ 2 = 0 := by decide
    have hp : φ ((2:ℤ)^q) = 0 := by rw [map_pow, h2, zero_pow hq.ne']
    change φ ((1 : Matrix ι ι ℤ) i j - (2:ℤ)^q * M i j) = _
    rw [map_sub, map_mul, hp, zero_mul, sub_zero, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  have hn : B.det ≠ 0 := by
    intro hz
    have hh : φ B.det = (B.map φ).det := φ.map_det B
    rw [hz, map_zero, hb, det_one] at hh
    exact zero_ne_one hh
  rw [he, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by decide))) hn

/-- A genuinely nonzero real-error window: after clearing denominators, the
    four errors can each be as large as a quarter unit. N = 2^(q+f). -/
theorem two_cut (s N a b c d u v w x : ℤ) (hs : 0 < s) (hn : 2*s*s ≤ N)
    (ha : 4*|s-a| ≤ s) (hd : 4*|s-d| ≤ s)
    (hb : 4*|b| ≤ s) (hc : 4*|c| ≤ s) :
    (a + N*u)*(d + N*x) - (b + N*v)*(c + N*w) ≠ 0 := by
  have la := le_abs_self (s-a); have ra := neg_le_abs (s-a)
  have ld := le_abs_self (s-d); have rd := neg_le_abs (s-d)
  have lb := le_abs_self b; have rb := neg_le_abs b
  have lc := le_abs_self c; have rc := neg_le_abs c
  have a1 : 0 ≤ 4*a-3*s := by omega
  have a2 : 0 ≤ 5*s-4*a := by omega
  have d1 : 0 ≤ 4*d-3*s := by omega
  have d2 : 0 ≤ 5*s-4*d := by omega
  have b1 : 0 ≤ s-4*b := by omega
  have b2 : 0 ≤ s+4*b := by omega
  have c1 : 0 ≤ s-4*c := by omega
  have c2 : 0 ≤ s+4*c := by omega
  have ss := mul_pos hs hs
  have al : 9*s*s ≤ 16*a*d := by
    nlinarith only [mul_nonneg a1 (show 0 ≤ d by omega), mul_nonneg hs.le d1]
  have au : 16*a*d ≤ 25*s*s := by
    nlinarith only [mul_nonneg a2 (show 0 ≤ d by omega), mul_nonneg hs.le d2]
  have lo : 0 < a*d-b*c := by
    nlinarith only [al, ss, mul_nonneg b1 c2, mul_nonneg b2 c1]
  have hi : a*d-b*c < N := by
    nlinarith only [au, ss, hn, mul_nonneg b1 c1, mul_nonneg b2 c2]
  intro hz
  have dv : N ∣ a*d-b*c := by
    refine ⟨b*w+v*c+N*v*w-a*x-u*d-N*u*x, ?_⟩
    linarith only [hz]
  exact (not_le.mpr hi) (Int.le_of_dvd lo dv)

section Contraction
variable {ι R : Type} [Fintype ι] [CommRing R]

def affine (b : Bool) (z : R) := if b then z else 1-z

def bit (b : Bool) : R := if b then 1 else 0

/-- Multilinear Boolean wire transform, valid even over non-fields. -/
theorem wire_delta (X Y : ι → Bool) :
    (∏ i, affine (Y i) (bit (R:=R) (X i))) = if Y = X then 1 else 0 := by
  classical
  by_cases h : Y = X
  · subst Y
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i _
    cases X i <;> simp [affine, bit]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, Y i ≠ X i := not_forall.mp (fun e => h (funext e))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : X i <;> cases hy : Y i <;> simp_all [affine, bit]

/-- Eq. tensor-deformed-contraction at the identity. A and B may themselves
    be arbitrary products of local tables, including isolated scalars. -/
theorem contraction_origin [DecidableEq ι] (A B : (ι → Bool) → R) :
    (∑ X, ∑ Y, A Y * B X * ∏ i, affine (Y i) (bit (R:=R) (X i))) =
      ∑ X, A X * B X := by
  classical
  simp [wire_delta]

/-- Signed affine coefficient extraction for a coupled source/target mode. -/
theorem mode_split (a b : Bool) (l k v w t : R) :
    affine a (l+v*t) * affine b (k+w*t) =
    affine a l * affine b k +
      ((if a then v else -v)*affine b k + (if b then w else -w)*affine a l)*t +
      (if a then v else -v)*(if b then w else -w)*t^2 := by
  cases a <;> cases b <;> simp [affine] <;> ring
end Contraction

section Staircase

theorem stair_diagonal (m q : ℕ) (i : Fin m) : stairs m q i i = stairScale m q := by
  simp [stairs, stairScale]

theorem stair_lower {m q : ℕ} (i j : Fin m) (h : j < i) :
    stairScale m q * 2^q ∣ stairs m q i j := by
  simp only [stairs, Matrix.of_apply, stairScale, ← pow_add]
  apply pow_dvd_pow
  rw [show (m-1)*q+q = (m-1+1)*q by ring]
  exact Nat.mul_le_mul_right q (by omega)

theorem stair_upper {m q : ℕ} (i j : Fin m) (h : i < j) :
    0 < stairs m q i j ∧ stairs m q i j ≤ (2:ℤ)^((m-2)*q) ∧
    (2:ℤ)^((m-2)*q) = stairScale m q / 2^q := by
  simp only [stairs, Matrix.of_apply]
  refine ⟨pow_pos (by decide) _, pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right q (by omega)), ?_⟩
  symm
  apply Int.ediv_eq_of_eq_mul_left (pow_ne_zero q (by decide))
  rw [stairScale, ← pow_add, show (m-2)*q+q = (m-2+1)*q by ring, show m-2+1=m-1 by omega]

end Staircase

section Precision
/-- Coordinatewise canonical, not a homomorphic, lift. -/
def creation (w P : ℕ) (a : ZMod (2^w)) : ZMod (2^P) := a.val

theorem creation_section {w P : ℕ} (h : w ≤ P) (a : ZMod (2^w)) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^w)) (creation w P a) = a := by
  rw [creation, map_natCast, ZMod.natCast_zmod_val]

/-- Later calls may reuse the very same representatives across multiple depths. -/
theorem creation_tower {w P Q : ℕ} (h : w ≤ P) (a : ZMod (2^w)) :
    creation P Q (creation w P a) = creation w Q a := by
  have ha : a.val < 2^P := lt_of_lt_of_le a.val_lt (Nat.pow_le_pow_right (by decide) h)
  simp only [creation, ZMod.val_natCast_of_lt ha]

theorem creation_defect {w P : ℕ} (h : w < P) :
    creation w P (-1) + 1 = ((2^w : ℕ) : ZMod (2^P)) ∧ creation w P (-1) ≠ -1 := by
  have hd : creation w P (-1) + 1 = ((2^w : ℕ) : ZMod (2^P)) := by
    rw [creation, ← ZMod.cast_eq_val, ZMod.cast_neg_one, sub_add_cancel]
  refine ⟨hd, ?_⟩
  intro he
  rw [he, neg_add_cancel] at hd
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h))
    (Nat.le_of_dvd (by exact pow_pos (by decide) w) ((ZMod.natCast_eq_zero_iff _ _).mp hd.symm))

theorem creation_not_hom {w P : ℕ} (h : w < P) :
    ¬ ∃ φ : ZMod (2^w) →+* ZMod (2^P), ∀ a, φ a = creation w P a := by
  rintro ⟨φ,hφ⟩
  exact (creation_defect h).2 (by rw [← hφ, map_neg, map_one])

theorem creation_not_additive {w P : ℕ} (hw : 0 < w) (h : w < P) :
    creation w P (-1 + 1) ≠ creation w P (-1) + creation w P 1 := by
  have h1 : creation w P 1 = 1 := by
    have hl : 1 < 2^w := by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) hw
    rw [creation, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hl, Nat.cast_one]
  rw [h1, neg_add_cancel]
  have hz : creation w P 0 = 0 := by simp [creation]
  rw [hz]
  exact fun he => (creation_defect h).2 (eq_neg_of_add_eq_zero_left he.symm)

end Precision

end Capacity
