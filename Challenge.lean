module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

namespace Capacity

open Real

/-- The root product uses num/den²; the common critical point is root17. -/

def num (u : ℝ) := 1 - 3*u^2
def den (u : ℝ) := num u + 2*u^3
def root17 : ℝ := (√17 - 1)/8

/-- Adjustable fee in exponential coordinates; x is the square of the scale. -/
def coefficient : ℝ := √((11 + 3*√17)/2) * exp ((√17 - 3)/4)
def oneFee (y x h : ℝ) : ℝ := x * exp ((y^2+h*(√(2*x+h^2)+h))/x-1)
def adjustable (N M : ℕ) (y Z : ℝ) : ℝ :=
  M * oneFee y (Z^2) (((N-1)/M : ℕ) : ℝ)

/-- A scaled log mass is zero or is separated from zero. -/
def atom (x : ℝ) : Prop := x = 0 ∨ 166/1000 ≤ x

/-- Two-cover estimates for the original rates, not assumptions on arbitrary integers. -/
def comparisons (H L x y z : ℝ) : Prop :=
  let s := x+y+z
  let D := (1933/4680)*H - (15000/517)*(y+z)
  let X := (7187/300000)*(H-41*L) - (625/517)*s
  (D < 11.596 ∧ (7187/150000)*H + y+z < (1250/517)*s + 1.36597) ∨
  (D < 13.134 ∧ (7187/150000)*H + y+z < (1250/517)*s + 1.27147) ∨
  ∃ A B C e f g : ℝ, C ≤ B ∧ C < 0 ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧
    e+f+g = 0.0945 ∧ (f = 0 ∨ f = 0.0945) ∧ (g = 0 ∨ g = 0.0945) ∧
    x+e+X < A ∧ y+f+X < B ∧ z+g+X < C ∧
    0.169*B + 0.277*(A+B+C-0.0945) ≤ 0.169*0.238 ∧ 0.384*A+B ≤ 0.0954 ∧
    (D < 14.05 ∨ (A ≤ 0.198 ∧ 0.384*A+B ≤ 0.088) ∨ A ≤ 0.117)

/-- At the refined rate the three log masses are scaled by 161597/4687500. -/
def refinedComparisons (H L x y z : ℝ) : Prop :=
  let s := x+y+z
  let D := (1933/4680)*H - (4687500/161597)*(y+z)
  let X := (7187/300000)*(H-41*L) - (390625/323194)*s
  (D < 11.596 ∧ (7187/150000)*H + y+z < (390625/161597)*s + 1.36597) ∨
  (D < 13.134 ∧ (7187/150000)*H + y+z < (390625/161597)*s + 1.27147) ∨
  ∃ A B C e f g : ℝ, C ≤ B ∧ C < 0 ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧
    e+f+g = 0.0945 ∧ (f = 0 ∨ f = 0.0945) ∧ (g = 0 ∨ g = 0.0945) ∧
    x+e+X < A ∧ y+f+X < B ∧ z+g+X < C ∧
    0.169*B + 0.277*(A+B+C-0.0945) ≤ 0.169*0.238 ∧ 0.384*A+B ≤ 0.0954 ∧
    (D < 14.05 ∨ (A ≤ 0.198 ∧ 0.384*A+B ≤ 0.088) ∨ A ≤ 0.117)

set_option warn.sorry false

/- Spectral extrema. -/
theorem sharpArch (r u : ℝ) (hr : 4*r^2 + r = 1) (hr0 : 0 ≤ r) (hu : 0 ≤ u) :
    num u * den r ^ 2 ≤ num r * den u ^ 2 ∧
    (num u * den r ^ 2 = num r * den u ^ 2 ↔ u = r) ∧
    1600 * num r < 1983 * den r ^ 2 := sorry

theorem root_product (u : ℝ) (hl : 0 ≤ u) (hu : u ≤ 1/2) :
    let P := fun v => 64*num v / den v^2
    P u ≤ P root17 ∧ (P u = P root17 ↔ u = root17) ∧ P root17 < 1983/25 := sorry

/-- Optimality concerns the adjustable expression, not the underlying measurement. -/
theorem fee_iff (C : ℝ) :
    (∀ (N : ℕ) (y : ℝ), 1 ≤ N → 1 ≤ y → ∃ (M : ℕ) (Z : ℝ),
      0 < M ∧ 0 < Z ∧ adjustable N M y Z ≤ y^2 + C*((N:ℝ)-1)*y) ↔ coefficient ≤ C := sorry

/-- Every maximizer of the cover ratio gives the same least uniform fee coefficient. -/
theorem shared_optimizer (r C : ℝ) (hr : 0 ≤ r) (_hr' : r ≤ 1/2)
    (hmax : ∀ u : ℝ, 0 ≤ u → u ≤ 1/2 → num u * den r^2 ≤ num r * den u^2) :
    (∀ (N : ℕ) (y : ℝ), 1 ≤ N → 1 ≤ y → ∃ (M : ℕ) (Z : ℝ),
      0 < M ∧ 0 < Z ∧ adjustable N M y Z ≤ y^2 + C*((N:ℝ)-1)*y) ↔
      √(7+12*r) * exp (2*r-1/2) ≤ C := sorry

/- Order-three masses: conditional linear implications. -/
theorem orderThreeBound (H L x y z : ℝ) (hl : 0.69314718 ≤ L)
    (hx : atom x) (hy : atom y) (hz : atom z)
    (hdis : 0 < y → 0 < z → y < 0.247 → z < 0.247 →
      y+z ≤ 0.368 ∧ (0.201 ≤ y ∨ 0.201 ≤ z))
    (h : comparisons H L x y z) :
    H < 41*L + (x+y+z) * (15000/517) * (5850000/4362877) := sorry

theorem refinedOrderBound (H L x y z : ℝ) (hl : 0.69314718 ≤ L)
    (hx : atom x) (hy : atom y) (hz : atom z)
    (hdis : 0 < y → 0 < z → y < 0.247 → z < 0.247 →
      y+z ≤ 0.368 ∧ (0.201 ≤ y ∨ 0.201 ≤ z))
    (h : refinedComparisons H L x y z) :
    H < 41*L + (x+y+z) * (4687500/161597) * (1828125000/1363465751) := sorry

theorem refinedPairBound (H L M : ℝ) (hl : 0.69314718 ≤ L) (hm : 0 ≤ M)
    (h : (2*0.17311-1/3)*H < 3*0.03120*M + 0.57908 ∨
         (0.10009736-1/12)*H < M/8 + 0.75453) :
    H < 65*L + (4687500/628651)*M := sorry

end Capacity
