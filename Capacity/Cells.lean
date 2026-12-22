module

public import Capacity.Definitions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Capacity

theorem adjacent (a b q R U V L M : ℝ) (ha : 0 < a)
    (h : Fits a b q R U L) (k : Fits a b q R V M) :
    a*(V-U-2*R) < M-L+q ∧ M-L-q < a*(V-U+2*R) := by
  obtain ⟨x,hx,kx,ly,uy⟩ := h
  obtain ⟨y,hy,ky,lz,uz⟩ := k
  constructor
  · linarith only [ly,uz,mul_le_mul_of_nonneg_left hy ha.le,mul_le_mul_of_nonneg_left kx ha.le]
  · linarith only [uy,lz,mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left ky ha.le]

theorem cross_bound (a q R u v l m : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hl : q ≤ l) (hm : q ≤ m)
    (hu : a*(u-2*R) < l+q) (hv : m-q < a*(v+2*R)) :
    u*m-v*l < q*(u+v) + 2*R*(l+m) := by
  have h₁ := mul_le_mul_of_nonneg_right hu.le (sub_nonneg.mpr hm)
  have h₂ := mul_lt_mul_of_pos_left hv (by linarith : 0 < l+q)
  apply (mul_lt_mul_iff_right₀ ha).mp
  linarith only [h₁,h₂]

theorem helly_radius (a b q R U V W L M N : ℝ)
    (ha : 0 < a) (hq : 0 < q) (hl : q ≤ M-L) (hm : q ≤ N-M)
    (h : Fits a b q R U L) (k : Fits a b q R V M) (j : Fits a b q R W N) :
    |(V-U)*(N-M)-(W-V)*(M-L)| < q*(W-U)+2*R*(N-L) := by
  obtain ⟨x,y⟩ := adjacent _ _ _ _ _ _ _ _ ha h k
  obtain ⟨z,t⟩ := adjacent _ _ _ _ _ _ _ _ ha k j
  have h₁ := cross_bound _ _ _ _ _ _ _ ha hq hl hm x t
  have h₂ := cross_bound _ _ _ _ _ _ _ ha hq hm hl z y
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂]

end Capacity
