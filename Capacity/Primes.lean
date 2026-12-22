module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace Capacity

/-- Norm and trace identities for the Eisenstein factor of a sum of cubes. -/
theorem cube_factor (x y : ℤ) :
    let N := x^2-x*y+y^2
    x^3+y^3 = (x+y)*N ∧ 4*N-(x+y)^2 = 3*(x-y)^2 ∧ N = (x+y)^2-3*x*y := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

/-- A primitive pair has exactly the single possible factor of 3 in the norm. -/
theorem ramified_norm (x y : ℤ) (h : ¬ (3 ∣ x ∧ 3 ∣ y)) :
    (3 ∣ x^2-x*y+y^2 ↔ 3 ∣ x+y) ∧ ¬ 9 ∣ x^2-x*y+y^2 := by
  have hp : Prime (3:ℤ) := by norm_num; decide
  have hd : 3 ∣ x^2-x*y+y^2 ↔ 3 ∣ x+y := by
    rw [(cube_factor x y).2.2, dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right 3 x) y)]
    exact ⟨hp.dvd_of_dvd_pow, fun e => dvd_pow e (by decide)⟩
  refine ⟨hd, fun hn => ?_⟩
  have hs := hd.mp ((show (3:ℤ) ∣ 9 by decide).trans hn)
  have hv : 9 ∣ (x+y)^2 := by
    simpa using (pow_dvd_pow_of_dvd hs 2)
  have he : 9 ∣ 3*(x*y) := by
    rw [show 3*(x*y) = (x+y)^2 - (x^2-x*y+y^2) by ring]
    exact dvd_sub hv hn
  have hx : 3 ∣ x*y := (mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp he
  apply h
  rcases hp.dvd_or_dvd hx with a|a
  · exact ⟨a,(dvd_add_right a).mp hs⟩
  · exact ⟨(dvd_add_left a).mp hs,a⟩

/-- Away from the common factor, the cubic forces multiplicative order three.
No lower bound on the residual characteristic is built into the assumptions. -/
theorem cubic_prime (p : ℕ) [hp : Fact p.Prime] (x y : ZMod p)
    (hs : x+y ≠ 0) (hn : x^2-x*y+y^2 = 0) :
    orderOf (-x/y) = 3 ∧ 3 ∣ p-1 ∧ 7 ≤ p := by
  have hy : y ≠ 0 := by
    intro h
    rw [h] at hn hs
    simp at hn hs
    exact hs hn
  have ht : (-x/y)^3 = 1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hy), one_mul]
    calc
      _ = y^3-(x+y)*(x^2-x*y+y^2) := by ring
      _ = y^3 := by rw [hn,mul_zero,sub_zero]
  have h1 : -x/y ≠ 1 := by
    intro h
    apply hs
    rw [div_eq_iff hy,one_mul] at h
    rw [← h,add_neg_cancel]
  have h0 : -x/y ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have ho : orderOf (-x/y) = 3 := orderOf_eq_prime ht h1
  have hd := ZMod.orderOf_dvd_card_sub_one h0
  rw [ho] at hd
  refine ⟨ho,hd,?_⟩
  have h2 := hp.out.two_le
  have h4 : p ≠ 4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ hp.out)
  omega

end Capacity
