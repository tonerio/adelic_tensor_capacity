module

public import Capacity.Spectral
public import Capacity.Gauge
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace Capacity

/-- After eliminating the first column, the second pivot may be negative. -/
theorem twoLayers (x c d : ℝ) :
    let p := min (x/2) (c-x/2)
    p + min p (d-p) = min (min x d) (2*c-x) := by
  intro p
  rw [add_min, add_sub_cancel, ← two_mul]
  unfold p
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  rw [show 2*(x/2) = x by ring, show 2*(c-x/2) = 2*c-x by ring]
  exact min_right_comm _ _ _

/-- Two readings with a shared lower slot: the robust minimum is at a kink or a boundary. -/
theorem pairedEnvelope (a b c e x d v : ℝ) (hd : d ≤ v) :
    min (pairCost a b c e x d) (pairCost a b c e x (max x d)) ≤ pairCost a b c e x v := by
  exact min_le_iff.mpr (minimize_pair a b c e x d v hd)

/-- Noncommutation visible only before passage to the quotient. -/
theorem invisibleClamp (d c n : ℕ) (hd : 0 < d) (hc : c < snap d n) (hr : c % d ≠ 0) :
    let u := min (snap d n) c
    let v := snap d (min n c)
    u / d - v / d = 0 ∧ u - v ≠ 0 := by
  have he := clamp_gap d c n hd
  rw [ite_eq_left hc] at he
  dsimp only
  constructor
  · rw [clamp_div, snap_div _ _ hd, snap_div _ _ hd, clamp_div, Nat.sub_self]
  · omega

open Polynomial

/-- A diagonal slice specialized to (X,1,1,1) cannot be a scalar square modulo two. -/
theorem sliceObstruction (c : ℤ) (P E : Polynomial ℤ) :
    X ≠ C c * P^2 + C 2 * E := by
  intro h
  have eq := congrArg (fun p : Polynomial ℤ => eval 0 (derivative p)) h
  simp [derivative_mul, pow_two] at eq
  have hh : (2:ℤ) ∣ 1 := by
    refine ⟨c * eval 0 P * eval 0 (derivative P) + eval 0 (derivative E), ?_⟩
    linarith only [eq]
  omega

/-- The signed trace in the ramified seventh-power case misses both remaining residues. -/
theorem seventhTrace (a : ZMod 13) :
    let v := (a^2 + 3 * 243^2) * 10
    let B := a^6 - 5*a^4*v + 6*a^2*v^2 - v^3
    B ≠ (-83)^7 ∧ B ≠ 43^7 := by
  fin_cases a <;> decide

end Capacity
