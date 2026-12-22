module

public import Capacity.Definitions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Capacity

/-! Finite precision Newton theorem. No division by j!, even in the
range in which some (or all) of the factorials are zero divisors. -/

section Differences
variable {R : Type} [CommRing R]

theorem falling_zero (x : R) : falling x 0 = 1 := rfl

theorem falling_succ (x : R) (j : ℕ) : falling x (j+1) = falling x j * (x-j) := rfl

def delta (f : R → R) (x : R) : R := f (x+1) - f x

def diffCoeffs (c : ℕ → R) (j : ℕ) : R := ((j : R) + 1) * c (j+1)

theorem falling_step (x : R) (j : ℕ) :
    falling (x+1) (j+1) - falling x (j+1) = ((j : R)+1) * falling x j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    have he := sub_eq_iff_eq_add.mp ih
    rw [falling_succ (x+1) (j+1), falling_succ x (j+1), he, falling_succ x j, Nat.cast_succ]
    ring

theorem delta_newton (n : ℕ) (c : ℕ → R) :
    delta (newton (n+1) c) = newton n (diffCoeffs c) := by
  funext x
  unfold delta newton
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [falling_zero, mul_one, sub_self, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub, falling_step]
  unfold diffCoeffs
  ring

theorem origin (n : ℕ) (c : ℕ → R) : newton n c 0 = c 0 := by
  have hz (j : ℕ) : falling (0 : R) (j+1) = 0 := by
    induction j with
    | zero => simp [falling]
    | succ j ih => rw [falling, ih, zero_mul]
  rw [newton, Finset.sum_range_succ']
  simp [hz, falling_zero]

theorem factorial_step (c : ℕ → R) (j : ℕ) :
    (j.factorial : R) * diffCoeffs c j = ((j+1).factorial : R) * c (j+1) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, diffCoeffs]
  ring

/-- A concrete extraction formula, even when j! is not invertible. -/
theorem newton_extract (n j : ℕ) (c : ℕ → R) (hj : j ≤ n) :
    (delta^[j] (newton n c)) 0 = (j.factorial : R) * c j := by
  induction j generalizing n c with
  | zero => simp [origin]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply, delta_newton, ih n _ (by omega), factorial_step]
end Differences

section Filtration
variable {p k t : ℕ}

/-- The additive orbit of one covers the quotient. We use integer lifts so
the lemma even covers the convention ZMod 0 = ℤ. -/
theorem deep_step (f : ZMod (p^k) → ZMod (p^k)) :
    (∀ x, deep p k t (f x - f 0)) ↔ (∀ x, deep p k t (delta f x)) := by
  constructor
  · intro h x
    obtain ⟨a, ha⟩ := h (x+1)
    obtain ⟨b, hb⟩ := h x
    refine ⟨a-b, ?_⟩
    rw [mul_sub, ← ha, ← hb, delta]
    ring
  · intro h x
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
    induction m using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := h (↑(↑m : ℤ))
      unfold delta at hb
      refine ⟨b+a, ?_⟩
      rw [Int.cast_add, Int.cast_one, mul_add, ← ha, ← hb]
      ring
    | pred m ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := h (↑(-(m : ℤ)) - 1)
      rw [delta, sub_add_cancel] at hb
      refine ⟨a-b, ?_⟩
      rw [Int.cast_sub, Int.cast_one, mul_sub, ← ha, ← hb]
      ring

theorem deep_values (f : ZMod (p^k) → ZMod (p^k)) :
    (∀ x, deep p k t (f x)) ↔ deep p k t (f 0) ∧ ∀ x, deep p k t (delta f x) := by
  rw [← deep_step]
  constructor
  · intro h
    refine ⟨h 0, fun x => ?_⟩
    obtain ⟨a, ha⟩ := h x
    obtain ⟨b, hb⟩ := h 0
    exact ⟨a-b, by rw [mul_sub, ← ha, ← hb]⟩
  · rintro ⟨⟨b,hb⟩,h⟩ x
    obtain ⟨a,ha⟩ := h x
    exact ⟨a+b, by rw [mul_add, ← ha, ← hb, sub_add_cancel]⟩

theorem newton_all (n : ℕ) (c : ℕ → ZMod (p^k)) :
    (∀ x, deep p k t (newton n c x)) ↔
    ∀ j ≤ n, deep p k t ((j.factorial : ZMod (p^k)) * c j) := by
  induction n generalizing c with
  | zero => simp [newton, falling]
  | succ n ih =>
    rw [deep_values, origin, delta_newton, ih]
    constructor
    · rintro ⟨h0,h⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => simpa only [factorial_step] using h j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      rw [factorial_step]
      exact h _ (by omega)

end Filtration

end Capacity
