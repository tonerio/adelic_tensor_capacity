module

public import Capacity.Definitions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Capacity

def pairCost (a b c e x v : ℝ) := min a (b+v) + min c (e+v) - min x v

/-- Tangency cancels the linear term. The two remaining summands are squares
times nonnegative factors on the half line. -/
theorem arch_gap (r u : ℝ) (hr : 4*r^2 + r = 1) :
    num r * den u ^ 2 - num u * den r ^ 2 =
      num r * ((den u - den r)^2 + 2*den r*(u-r)^2*(2*u+r)) := by
  have h : 2*num r - den r = 2*r*num r := by
    unfold den num
    linear_combination (r-1)*hr
  unfold den num at *
  linear_combination 3*(r^2-u^2)*(1-3*r^2+2*r^3)*h

theorem arch_rational (r : ℝ) (hr : 4*r^2+r = 1) (hr0 : 0 ≤ r) :
    1600 * num r < 1983 * den r ^ 2 := by
  have bound : r < 39039/100000 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hr0]
  have id : 256*(1983 * den r ^ 2 - 1600 * num r) = 145475 - 372639*r := by
    unfold den num
    linear_combination (507648*r^4-1649856*r^3+1681584*r^2-325212*r+47427)*hr
  linarith only [bound,id]

/-- If the second branch is active at v below the kink, lower v to d.
Otherwise raise it to x. No differentiability or strict ordering is needed. -/
theorem minimize_pair (a b c e x d v : ℝ) (h : d ≤ v) :
    pairCost a b c e x d ≤ pairCost a b c e x v ∨
    pairCost a b c e x (max x d) ≤ pairCost a b c e x v := by
  unfold pairCost
  rcases le_total x v with hv|hv
  · right
    rw [min_eq_left hv, min_eq_left (le_max_left x d)]
    have hh := max_le hv h
    exact sub_le_sub (add_le_add (min_le_min le_rfl (add_le_add_right hh _))
      (min_le_min le_rfl (add_le_add_right hh _))) le_rfl
  have hx := h.trans hv
  rw [max_eq_left hx, min_eq_right hx, min_self, min_eq_right hv]
  rcases le_total (e+v) c with hc|hc
  · left
    rw [min_eq_right hc, min_eq_right ((add_le_add_right h e).trans hc)]
    have hh := min_le_min (le_refl a) (add_le_add_right h b)
    linarith
  · right
    rw [min_eq_left hc, min_eq_left (hc.trans (add_le_add_right hv e))]
    have ha := min_le_left a (b+x)
    have hb := min_le_right a (b+x)
    rcases le_total a (b+v) with t|t
    · rw [min_eq_left t]; linarith
    · rw [min_eq_right t]; linarith

/-- Joint lower estimate at q (four affine branches in the contact model). -/
def joint (q x c t : ℝ) :=
  min (min (x/2+c/q) (3*x/2+2/q)) (min (x/2+1/q) (-x/2+(c+1)/q)+t)

theorem short_triple (x t : ℝ) (hx : 3/4 ≤ x) (ht : 1/2 ≤ t) (hu : x ≤ 15/16) :
    15/8 ≤ joint 2 x (5/2) t + joint 4 x (5/2) t - min x t := by
  have h := minimize_pair (min (x/2+(5/2)/2) (3*x/2+2/2))
    (min (x/2+1/2) (-x/2+(5/2+1)/2)) (min (x/2+(5/2)/4) (3*x/2+2/4))
    (min (x/2+1/4) (-x/2+(5/2+1)/4)) x (1/2) t ht
  rw [max_eq_left (by linarith : (1:ℝ)/2 ≤ x)] at h
  have he (v : ℝ) (hv : v = 1/2 ∨ v = x) :
      joint 2 x (5/2) v + joint 4 x (5/2) v - min x v = 15/8 := by
    unfold joint
    rw [min_eq_left (by linarith : x/2+(5/2)/2 ≤ 3*x/2+2/2),
        min_eq_left (by linarith : x/2+1/2 ≤ -x/2+(5/2+1)/2),
        min_eq_left (by linarith : x/2+(5/2)/4 ≤ 3*x/2+2/4),
        min_eq_right (by linarith : -x/2+(5/2+1)/4 ≤ x/2+1/4)]
    rcases hv with rfl|rfl <;> simp only [min_def] <;> split_ifs <;> linarith
  rcases h with h|h
  · exact (he _ (.inl rfl)).ge.trans h
  · exact (he _ (.inr rfl)).ge.trans h

/-- Uniform long-flag tail. This is the actual fourth-slot term after
removing the shared pair, not the isolated one-layer estimate. -/
theorem long_fourth (s u t : ℝ) (hs : 0 ≤ s) (hu : 1 ≤ u) (hv : u ≤ 5/4)
    (ht : 1+s ≤ t) :
    let x := (17/50)*(1+s)*u
    joint 4 x (3+s) t - min x t = (3+s)/4 - x/2 ∧
    min (17/50*s*u/2) (s/4-17/50*s*u/2) = s/4-17/50*s*u/2 := by
  intro x
  have h₁ : 17/50*(1+s) ≤ x := by unfold x; nlinarith
  have h₂ : x ≤ 17/40*(1+s) := by unfold x; nlinarith
  constructor
  · unfold joint
    rw [min_eq_left (by linarith : x ≤ t)]
    simp only [min_def]
    split_ifs <;> linarith
  · exact min_eq_right (by nlinarith)

end Capacity
