module

public import Capacity.Definitions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace Capacity

/-- The price of two order-three sources after eliminating the common unknown. -/
theorem charge_elimination (A B C x y z e f g X : ℝ) (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z)
    (hcb : C ≤ B) (he : e+f+g = 0.0945)
    (u : x+e+X < A) (v : y+f+X < B) (w : z+g+X < C)
    (hs : 0.169*B + 0.277*(A+B+C-0.0945) ≤ 0.169*0.238)
    (hk : 0.384*A+B ≤ 0.0954) (h0 : -(0.277)*(x+y+z) ≤ X) :
    y+f < 0.238 ∧ z+g < 0.238 ∧
    y+f+0.384*e < 0.0954 + 0.384*(y+z) ∧ z+g+0.384*e < 0.0954 + 0.384*(y+z) := by
  have ht : 0.169*(x+y+z) < A+B+C-0.0945 := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [v,ht,hs,h0]
  · linarith only [w,ht,hs,h0,hcb]
  · linarith only [u,v,h0,hk,px,py,pz]
  · linarith only [u,w,h0,hk,hcb,px,py,pz]

/-- At the certified thresholds both support masses at the two larger terms vanish. -/
theorem two_empty (y z e f g : ℝ) (hy : atom y) (hz : atom z)
    (hdis : 0 < y → 0 < z → y < 0.247 → z < 0.247 →
      y+z ≤ 0.368 ∧ (0.201 ≤ y ∨ 0.201 ≤ z))
    (pe : 0 ≤ e) (pf : 0 ≤ f) (pg : 0 ≤ g) (he : e+f+g = 0.0945)
    (hf : f = 0 ∨ f = 0.0945) (hg : g = 0 ∨ g = 0.0945)
    (hy' : y+f < 0.238) (hz' : z+g < 0.238)
    (uy : y+f+0.384*e < 0.0954 + 0.384*(y+z))
    (uz : z+g+0.384*e < 0.0954 + 0.384*(y+z)) :
    y = 0 ∧ z = 0 := by
  rcases hy with ry|ry <;> rcases hz with rz|rz
  · exact ⟨ry,rz⟩
  · exfalso; linarith only [ry,rz,uz,pg,pe]
  · exfalso; linarith only [ry,rz,uy,pf,pe]
  · have f0 := hf.resolve_right (by linarith only [ry,hy'])
    have g0 := hg.resolve_right (by linarith only [rz,hz'])
    obtain ⟨htot,htwo⟩ := hdis (by linarith) (by linarith) (by linarith) (by linarith)
    exfalso
    rcases htwo with hm|hm <;> linarith only [hm,htot,uy,uz,he,f0,g0]

/-- Linear last step for the smaller pair searches, after ordering B first
and using the split constants in the table. The bounds are conditional. -/
theorem power_switch (H L : ℝ) (hl : 0.69314718 ≤ L)
    (h : (0.17311-1/6)*H < 0.244 ∨ (0.10009-1/12)*H < 0.6385) :
    H < 55*L := by
  rcases h with h|h <;> linarith

end Capacity
