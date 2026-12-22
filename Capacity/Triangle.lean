module

public import Capacity.Definitions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section

namespace Capacity

/-- Cutting out both corners removes exactly floor(d²/4) labels. -/
lemma corner_count (a b k : ℕ) (ha : k ≤ a) (hb : k ≤ b) :
    2 * (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
      if i+j < k then (1:ℕ) else 0) = k*(k+1) := by
  have row (i : ℕ) :
      (∑ j ∈ Finset.range b, if i+j < k then (1:ℕ) else 0) = k-i := by
    have hset : (Finset.range b).filter (fun j => i+j < k) = Finset.range (k-i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hset]
    simp
  simp_rw [row]
  have eq : (∑ i ∈ Finset.range a, (k-i)) = ∑ i ∈ Finset.range k, (k-i) := by
    symm
    refine Finset.sum_subset (Finset.range_mono ha) ?_
    intro i _ hi
    simp only [Finset.mem_range] at hi
    omega
  rw [eq]
  have hr : (∑ i ∈ Finset.range k, (k-i)) = ∑ i ∈ Finset.range k, (i+1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    omega
  rw [two_mul]
  conv_lhs => rhs; rw [hr]
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr (g := fun _ => k+1) rfl (by
    intro i hi
    simp only [Finset.mem_range] at hi
    omega)]
  simp

theorem route_square (x y z t q : ℤ) :
    q*(y+z-t)^2 + q*(x^2 + 2*x*(z-t)) + q*(2*x*y) = q*(x+y+z-t)^2 := by ring


end Capacity
