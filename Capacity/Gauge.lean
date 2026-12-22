module

public import Capacity.Newton
public import Mathlib.Algebra.Group.Basic

@[expose] public section
noncomputable section

namespace Capacity

/-- Equal observations kill the coboundary of any change of section. -/
theorem gauge_difference {S Q V : Type*} [AddCommGroup V]
    (π : S → Q) (k : S → V) (b : Q → V) (y z : S) (h : π y = π z) :
    (k y - b (π y)) - (k z - b (π z)) = k y - k z := by
  rw [h, sub_sub_sub_cancel_right]

/-- Two paths of arbitrary length can share an observation. They have different
gauge residuals exactly when the internal coordinates separate their endpoints. -/
theorem path_separation {S Q V : Type*} [AddCommGroup V]
    (π : S → Q) (k : S → V) (b : Q → V) (y z : S)
    (hk : ∀ i j, π i = π j → k i = k j → i = j) (h : π y = π z) :
    ((k y - b (π y)) - (k z - b (π z)) ≠ 0 ↔ y ≠ z) := by
  rw [gauge_difference π k b y z h, sub_ne_zero]
  exact ⟨fun hn e => hn (congrArg k e), fun hn e => hn (hk y z h e)⟩

/-- On a chain every order-preserving idempotent interior projection has
the same observed value on the two orders of composition with an upper cut.
In fact the absorption identity itself only needs monotonicity and idempotence. -/
theorem cap_absorb {α : Type*} [LinearOrder α] (P : α → α) (hm : Monotone P)
    (hi : ∀ a, P (P a) = P a) (x c : α) :
    P (min (P x) c) = P (min x c) := by
  rw [hm.map_min, hi, hm.map_min]

theorem snap_div (d n : ℕ) (hd : 0 < d) : snap d n / d = n / d :=
  Nat.mul_div_cancel_left _ hd

theorem clamp_div (d c n : ℕ) : min n c / d = min (n / d) (c / d) := by
  rcases le_total n c with h | h
  · rw [min_eq_left h, min_eq_left (Nat.div_le_div_right h)]
  · rw [min_eq_right h, min_eq_right (Nat.div_le_div_right h)]

theorem clamp_gap (d c n : ℕ) (hd : 0 < d) :
    snap d (min n c) + (if c < snap d n then c % d else 0) = min (snap d n) c := by
  have hn : snap d n ≤ n := Nat.mul_div_le n d
  split
  next h =>
    rw [min_eq_right (h.le.trans hn), min_eq_right h.le, Nat.add_comm]
    exact Nat.mod_add_div _ _
  next h =>
    have hc := le_of_not_gt h
    rw [Nat.add_zero, min_eq_left hc]
    have hp : snap d n / d ≤ c / d := Nat.div_le_div_right hc
    rw [snap_div d n hd] at hp
    unfold snap
    rw [clamp_div, min_eq_left hp]

/-- Noncommutation occurs somewhere exactly for a nonaligned cap. -/
theorem clamp_iff (d c : ℕ) (hd : 0 < d) :
    (∃ n, min (snap d n) c ≠ snap d (min n c)) ↔ c % d ≠ 0 := by
  constructor
  · rintro ⟨n,hn⟩ h
    exact hn (by simpa [h] using (clamp_gap d c n hd).symm)
  · intro h
    have hc : c < snap d (d*(c+1)) := by
      unfold snap
      rw [Nat.mul_div_cancel_left _ hd]
      exact Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hd)
    refine ⟨d*(c+1), fun he => h ?_⟩
    have e := clamp_gap d c (d*(c+1)) hd
    rw [ite_eq_left hc, he] at e
    omega

end Capacity
