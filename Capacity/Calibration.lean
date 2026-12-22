module

public import Capacity.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Capacity

/-- The gap obstruction is independent of the common grid denominator. -/
theorem grid_necessary (M R t : ℤ) (hm : 2 ≤ M) (ht : 0 < t) (h : calibrated M R t) :
    1 ≤ R ∧ 2*M+1 ≤ (3+R)*t := by
  obtain ⟨p,b,s,x,y,z,hs,hp,_,hx,_,_,xl,xu,yl,yu,zl,zu,h₁,h₂,h₃⟩ := h
  unfold ceilCell at h₁ h₂ h₃
  have hp' : 0 < p := by omega
  have hn : y-x < z-y := by
    apply lt_of_mul_lt_mul_left _ hp'.le
    linarith only [h₁.1,h₂.2,h₃.1]
  have hstep : p*1 ≤ p*((z-y)-(y-x)) :=
    mul_le_mul_of_nonneg_left (by omega) hp'.le
  have hcap : p < 4*(s*t) := by linarith only [hstep,h₁.2,h₂.1,h₃.2]
  have hmin : M ≤ y-x := by
    by_contra! he
    have le := mul_le_mul_of_nonneg_left (show y-x ≤ M-1 by omega) hp'.le
    have lt := mul_lt_mul_of_pos_right hcap (show 0 < M-1 by omega)
    linarith only [le,lt,h₁.2,h₂.1,mul_pos hs ht]
  constructor
  · by_contra! he
    have hr := mul_nonpos_of_nonneg_of_nonpos ht.le (show R ≤ 0 by omega)
    linarith only [xl,xu,yl,yu,zl,zu,hr,hn]
  · rw [mul_comm (3+R) t]
    omega

/-- One construction covers coarse and fine grids. On fine grids shift the
intercept down so that the middle reading is on the closed upper wall. -/
theorem grid_sufficient (M R t : ℤ) (hm : 2 ≤ M) (ht : 0 < t)
    (hr : 1 ≤ R) (hz : 2*M+1 ≤ (3+R)*t) : calibrated M R t := by
  let m := max M t
  let s := 2*m+1
  let Δ := max 0 (s-4*M)
  let b := s*(4*M+3)-Δ
  have hM : M ≤ m := le_max_left _ _
  have hT : t ≤ m := le_max_right _ _
  have hs : 0 < s := by unfold s; omega
  have hΔ : 0 ≤ Δ ∧ Δ < s ∧ 0 ≤ Δ+4*M-s ∧ Δ+4*M-s < s := by
    unfold Δ s
    omega
  have hs' : s ≤ 8*M*t := by
    have a := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ M by omega)
    have c := mul_le_mul_of_nonneg_right hm ht.le
    unfold s m
    linarith [show max M t ≤ M+t by omega]
  have hb : 0 ≤ b := by
    unfold b
    linarith only [hΔ.2.1, hs, mul_pos hs (show 0 < M by omega)]
  have hR := mul_le_mul_of_nonneg_left hr ht.le
  have hu : 2*m+1 ≤ t*(3+R) := by
    unfold m
    rcases le_total M t with h | h
    · rw [max_eq_right h]; linarith only [hR, ht]
    · rw [max_eq_left h]; linarith only [hz]
  refine ⟨8*M*t,b,s,0,m,2*m+1,hs,hs',hb,le_rfl,by omega,by omega,?_,?_,?_,?_,?_,hu,?_,?_,?_⟩
  · linarith only [hR]
  · linarith only [hR,ht]
  · linarith only [hR,hT]
  · linarith only [hu,hR,ht]
  · linarith only [hR,hT]
  all_goals
    unfold ceilCell
    unfold b
    have p₁ := mul_nonneg hΔ.1 ht.le
    have p₂ := mul_lt_mul_of_pos_right hΔ.2.1 ht
    have p₃ := mul_nonneg hΔ.2.2.1 ht.le
    have p₄ := mul_lt_mul_of_pos_right hΔ.2.2.2 ht
    unfold s at *
    constructor <;> linarith only [p₁,p₂,p₃,p₄]

end Capacity
