module

public import Capacity.Definitions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace Capacity

open Real

theorem critical_root :
    0 < root17 ∧ 2*root17 < 1 ∧ 4*root17^2 + root17 = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have h0 := Real.sqrt_nonneg 17
  unfold root17
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient
  positivity

/-- Exact polynomial gap after replacing the exponential by its tangent. -/
theorem fee_gap (u t : ℝ) (hu : 2*u^2+u = 2) :
    (1+t)*u^2*(1+t-u)^2 - (1+u)*t^2 =
      (t-u)^2*(u^2*t+(1-u)^2) := by
  linear_combination t*(t-u)*hu

theorem angular_bound (h x t u K : ℝ) (hx : 0 < x) (ht : 0 ≤ t)
    (hu : 2*u^2+u = 2) (hp : 0 < u) (hl : u < 1)
    (htx : t^2*x = 2*h^2*(1+t)) (hk : K*u^2 = 4*(1+u)) :
    K*h^2 ≤ 2*x*(exp (t-u))^2 := by
  have h₁ : (1+u)*t^2 ≤ (1+t)*u^2*(1+t-u)^2 := by
    rw [← sub_nonneg, fee_gap u t hu]
    positivity
  have h₂ : (1+t-u)^2 ≤ exp (t-u)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (t-u)]) 2
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ := mul_le_mul_of_nonneg_right h₃ hx.le
  apply (mul_le_mul_iff_right₀ (show 0 < u^2*(1+t) by positivity)).mp
  calc
    _ = (K*u^2)*(t^2*x)/2 := by rw [htx]; ring
    _ = 2*((1+u)*t^2*x) := by rw [hk]; ring
    _ ≤ 2*((1+t)*u^2*exp (t-u)^2*x) := by linarith only [h₄]
    _ = _ := by ring

/-- The common critical constant controls every scale, including h=0. -/
theorem one_fee_bounds (y x h : ℝ) (hy : 0 < y) (hx : 0 < x) (hh : 0 ≤ h) :
    y^2 ≤ oneFee y x h ∧ coefficient*h*y ≤ oneFee y x h := by
  let s := y^2/x
  let t := h*(√(2*x+h^2)+h)/x
  let u := 2*root17
  let K := (11 + 3*√17)/2
  have hK : 0 < K := by unfold K; positivity
  have hx' : x*s = y^2 := mul_div_cancel₀ _ hx.ne'
  have ht : 0 ≤ t := by unfold t; positivity
  have hf : oneFee y x h = x * exp (s+t-1) := by unfold oneFee s t; rw [add_div]
  rw [hf]
  constructor
  · have hs : s ≤ exp (s+t-1) := by linarith only [ht, Real.add_one_le_exp (s+t-1)]
    exact hx' ▸ mul_le_mul_of_nonneg_left hs hx.le
  · have htx : t^2*x = 2*h^2*(1+t) := by
      have hv := Real.sq_sqrt (show 0 ≤ 2*x+h^2 by positivity)
      unfold t
      field_simp
      linear_combination h^2*hv
    obtain ⟨hp,hl,he⟩ := critical_root
    have hu : 2*u^2+u = 2 := by unfold u; linarith
    have hk : K*u^2 = 4*(1+u) := by
      have hv := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
      unfold K u root17
      linear_combination (3*√17+5)/32*hv
    have ha := angular_bound h x t u K hx ht hu (by unfold u; positivity) hl htx hk
    have hb : 2*y^2 ≤ x*exp (s-1/2)^2 := by
      rw [pow_two (exp _), ← Real.exp_add, show s-1/2+(s-1/2) = 2*s-1 by ring]
      have hb' : 2*s ≤ exp (2*s-1) := by linarith only [Real.add_one_le_exp (2*s-1)]
      linarith only [hx',mul_le_mul_of_nonneg_left hb' hx.le]
    have hconst : coefficient = √K * exp (u-1/2) := by
      unfold coefficient K u root17
      rw [show 2*((√17-1)/8)-1/2 = (√17-3)/4 by ring]
    have heq : exp (s+t-1) = exp (t-u) * exp (s-1/2) * exp (u-1/2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hconst, heq]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have prod := mul_le_mul ha hb (by positivity) (by positivity)
    have step := mul_le_mul_of_nonneg_right prod (sq_nonneg (exp (u-1/2)))
    simp only [mul_pow, Real.sq_sqrt hK.le]
    linarith only [step]

/-- The floor cannot lower Mh by a full sublist. -/
theorem sublist_floor (N M : ℕ) (hm : 0 < M) :
    (N:ℝ) ≤ M + (M:ℝ)*(((N-1)/M : ℕ) : ℝ) := by
  have a := Nat.mod_add_div (N-1) M
  have b := Nat.mod_lt (N-1) hm
  exact_mod_cast (show N ≤ M + M*((N-1)/M) by omega)

/-- Lower envelope for the exponential of every adjustable fee. -/
theorem fee_lower (N M : ℕ) (y Z : ℝ) (hm : 0 < M) (hy : 0 < y) (hz : 0 < Z) :
    coefficient*N*y^2 ≤ (y+coefficient)*adjustable N M y Z := by
  let h : ℝ := ((N-1)/M : ℕ)
  obtain ⟨h₁,h₂⟩ := one_fee_bounds y (Z^2) h hy (by positivity) (by unfold h; positivity)
  have hp := coefficient_pos
  have ha := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ coefficient*M by positivity)
  have hb := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ y*M by positivity)
  have hc := mul_le_mul_of_nonneg_right (sublist_floor N M hm) (show 0 ≤ coefficient*y^2 by positivity)
  change _ ≤ (y+coefficient)*(M*oneFee y (Z^2) h)
  change ((N:ℝ))*(coefficient*y^2) ≤ (M+M*h)*(coefficient*y^2) at hc
  linarith only [ha,hb,hc]

/-- No smaller uniform coefficient is possible even if both parameters
are free. A single positive gap works for every M,Z at the exhibited N,y. -/
theorem fee_obstruction (C : ℝ) (hc : C < coefficient) :
    ∃ (N : ℕ) (y ε : ℝ), 1 ≤ N ∧ 1 ≤ y ∧ 0 < ε ∧ ∀ (M : ℕ) (Z : ℝ),
      0 < M → 0 < Z → y^2 + C*((N:ℝ)-1)*y + ε ≤ adjustable N M y Z := by
  have hp := coefficient_pos
  have hd := sub_pos.mpr hc
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((1+C*coefficient)/(coefficient-C)))
  let y : ℝ := n
  have hy : 1 < y := (le_max_left _ _).trans_lt hn
  have hy' : 0 < y := by linarith
  have hq : 1+C*coefficient < y*(coefficient-C) :=
    (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  let N := n^2+1
  have hN : (N:ℝ) = y^2+1 := by unfold N y; push_cast; rfl
  let low := coefficient*N*y^2 / (y+coefficient)
  let target := y^2 + C*((N:ℝ)-1)*y
  have hlt : target < low := by
    unfold target low
    rw [hN, lt_div_iff₀ (by positivity : 0 < y+coefficient)]
    linarith only [mul_pos (pow_pos hy' 3) (sub_pos.mpr hq)]
  refine ⟨N,y,low-target,by unfold N; omega,hy.le,sub_pos.mpr hlt,?_⟩
  intro M Z hm hz
  have hh : low ≤ adjustable N M y Z :=
    (div_le_iff₀ (by positivity : 0 < y+coefficient)).mpr
      (by rw [mul_comm (adjustable N M y Z)]; exact fee_lower N M y Z hm hy' hz)
  change target + (low-target) ≤ _
  linarith only [hh]

/-- The secant estimate follows from two exponential tangents. -/
theorem exp_secant (l θ : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) :
    exp (l*θ) ≤ 1-l+l*exp θ := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(l*θ))) (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ-l*θ)) hl
  apply (mul_le_mul_iff_left₀ (exp_pos (-(l*θ)))).mp
  rw [← exp_add, add_neg_cancel, exp_zero, add_mul, mul_assoc, ← exp_add, ← sub_eq_add_neg]
  linarith only [h₁,h₂]

/-- Real-variable upper certificate: q is the reciprocal sublist count
times N−1, before taking the floor. -/
theorem one_fee_upper (y h q a u : ℝ) (hy : 0 < y) (hh : 0 ≤ h) (hq : h ≤ q)
    (ha : 0 < a) (hu : 0 < u) (hu' : u ≤ 1) (hk : a^2*u^2 = 1+u)
    (hc : a*q ≤ y) :
    oneFee y (y^2+a*q*y) h ≤ y^2-a*q*y+2*a*q*y*exp (u-1/2) := by
  let D := a*q*y
  let x := y^2+D
  have hq' := hh.trans hq
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : D ≤ y^2 := by
    unfold D
    rw [sq y]
    exact mul_le_mul_of_nonneg_right hc hy.le
  have hx : 0 < x := by unfold x; positivity
  have hh' : a*h ≤ y := (mul_le_mul_of_nonneg_left hq ha.le).trans hc
  have hu2 : 1 ≤ u*a^2 := by
    have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hu.le) (sq_nonneg a)
    nlinarith only [hk,he,hu]
  have hs : √(2*x+h^2)+h ≤ 2*u*a*y := by
    rw [← le_sub_iff_add_le, Real.sqrt_le_iff]
    constructor
    · apply (mul_le_mul_iff_right₀ ha).mp
      linarith only [hh',hy,mul_le_mul_of_nonneg_right hu2 hy.le]
    · have hf := mul_le_mul_of_nonneg_left hh' (show 0 ≤ u*y by positivity)
      have hxy : x ≤ 2*y^2 := by unfold x; linarith
      linarith only [hxy,hf,congrArg (fun t => t*y^2) hk]
  have ht : h*(√(2*x+h^2)+h) ≤ 2*D*u := by
    have he := mul_le_mul hq hs (by positivity) (by positivity)
    unfold D
    linarith only [he]
  let l := 2*D/x
  have hl : 0 ≤ l := by unfold l; positivity
  have hl' : l ≤ 1 := by unfold l; rw [div_le_iff₀ hx]; unfold x; linarith
  have hr : (y^2+h*(√(2*x+h^2)+h))/x - 1 ≤ l*(u-1/2) := by
    have hlx : l*x = 2*D := div_mul_cancel₀ _ hx.ne'
    rw [sub_le_iff_le_add,div_le_iff₀ hx]
    have he : x = y^2+D := rfl
    linarith only [ht,he,congrArg (fun t => t*(u-1/2)) hlx]
  have he := (Real.exp_le_exp.mpr hr).trans (exp_secant _ _ hl hl')
  change x*exp ((y^2+h*(√(2*x+h^2)+h))/x - 1) ≤ _
  refine (mul_le_mul_of_nonneg_left he hx.le).trans_eq ?_
  unfold l
  field_simp
  unfold x D
  ring

/-- An explicit upper choice, including the single-window and integer-boundary cases. -/
theorem fee_upper (N : ℕ) (y : ℝ) (hn : 1 ≤ N) (hy : 0 < y) :
    ∃ (M : ℕ) (Z : ℝ), 0 < M ∧ 0 < Z ∧
      adjustable N M y Z ≤ y^2 + coefficient*((N:ℝ)-1)*y := by
  let a := √((11 + 3*√17)/2)/2
  let u := 2*root17
  let b := (N:ℝ)-1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast hn)
  let M := ⌊a*b/y⌋₊+1
  have hm : 0 < M := Nat.succ_pos _
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  let q := b/M
  let h : ℝ := ((N-1)/M : ℕ)
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq : h ≤ q := by
    unfold q
    rw [le_div_iff₀ hm']
    have he := Nat.div_mul_le_self (N-1) M
    unfold b h
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hn]
    exact_mod_cast he
  have hc : a*q ≤ y := by
    have hr : a*b/y < M := by simpa [M] using Nat.lt_floor_add_one (a*b/y)
    unfold q
    rw [← mul_div_assoc, div_le_iff₀ hm',mul_comm y]
    exact ((div_lt_iff₀ hy).mp hr).le
  have hmax : (M:ℝ)*y ≤ y+a*b := by
    have hr : (M:ℝ)-1 ≤ a*b/y := by
      simpa [M] using Nat.floor_le (show 0 ≤ a*b/y by positivity)
    linarith only [(le_div_iff₀ hy).mp hr]
  have hk : a^2*u^2 = 1+u := by
    unfold a u root17
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hv := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
    linear_combination (3*√17+5)/128*hv
  have hu : 0 < u := mul_pos (by norm_num) critical_root.1
  have he := one_fee_upper y h q a u hy (by unfold h; positivity) hq ha hu
    critical_root.2.1.le hk hc
  let x := y^2+a*q*y
  have hx : 0 < x := by unfold x; positivity
  refine ⟨M,√x,hm,Real.sqrt_pos.mpr hx,?_⟩
  unfold adjustable
  rw [Real.sq_sqrt hx.le]
  refine (mul_le_mul_of_nonneg_left he hm'.le).trans ?_
  have hC : coefficient = 2*a*exp (u-1/2) := by
    unfold coefficient a u root17
    rw [show 2*((√17-1)/8)-1/2 = (√17-3)/4 by ring]
    ring
  have hqeq : (M:ℝ)*q = b := mul_div_cancel₀ _ hm'.ne'
  rw [hC]
  change _ ≤ y^2 + 2*a*exp (u-1/2)*b*y
  linarith only [mul_le_mul_of_nonneg_right hmax hy.le,
    congrArg (fun t => a*t*y) hqeq, congrArg (fun t => a*t*y*exp (u-1/2)) hqeq]

end Capacity
