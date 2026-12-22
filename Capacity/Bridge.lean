module

public import Capacity.Fee
public import Capacity.Spectral

@[expose] public section
noncomputable section

namespace Capacity

/-- Identification from the extremal property alone. -/
theorem maximizer_root (r : ℝ) (hr : 0 ≤ r)
    (hmax : ∀ u : ℝ, 0 ≤ u → u ≤ 1/2 → num u * den r^2 ≤ num r * den u^2) :
    r = root17 := by
  obtain ⟨h₁,h₂,h₃⟩ := critical_root
  have hcut : root17 ≤ 1/2 := by linarith
  have hnum : 0 < num root17 := by unfold num; nlinarith
  have hden : 0 < den root17 := by unfold den; positivity
  by_contra h
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hn := sub_nonpos.mpr (hmax root17 h₁.le hcut)
  rw [arch_gap root17 r h₃] at hn
  exact (not_lt_of_ge hn) (by positivity)

theorem den_pos (u : ℝ) (hl : 0 ≤ u) (hu : u ≤ 1/2) : 0 < den u := by
  have h : 0 < num u := by unfold num; nlinarith
  unfold den
  positivity

end Capacity
