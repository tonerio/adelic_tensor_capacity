module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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

/-- Cut expression and the layer realizing its minimum for positive sorted sizes. -/
def width (a b c : ℤ) := a*b - (max 0 (a+b-c))^2/4
def cut (a b c h : ℤ) := (a-h)*(b-h)+c*h
/-- Each pair in the central layer has exactly one third coordinate. -/
def middle (a b c : ℕ) : Finset (ℕ × ℕ) :=
  let t := (a+b+c-3)/2
  ((Finset.range a) ×ˢ (Finset.range b)).filter (fun p => p.1+p.2 ≤ t ∧ t < p.1+p.2+c)

def stairs (m q : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (2 : ℤ)^((m - 1 + i.val - j.val)*q)
def stairScale (m q : ℕ) : ℤ := 2^((m-1)*q)
def stairError {m : ℕ} (q : ℕ) (i j : Fin m) : ℤ := if i < j then -stairs m q i j else 0

/-- Membership in a principal ideal without division by a factorial. -/
def deep (p k t : ℕ) (z : ZMod (p^k)) : Prop := ∃ w, z = (p : ZMod (p^k))^t * w
section
variable {R : Type} [CommRing R]
def falling (x : R) : ℕ → R
  | 0 => 1
  | j+1 => falling x j * (x - j)
def newton (n : ℕ) (c : ℕ → R) (x : R) : R :=
  ∑ i ∈ Finset.range (n+1), c i * falling x i
end
def snap (d n : ℕ) := d * (n / d)

def Fits (a b q R U L : ℝ) : Prop :=
  ∃ x, U-R ≤ x ∧ x ≤ U+R ∧ L-q < a*x+b ∧ a*x+b ≤ L

/-- The latent inputs in calibrated are x/t,y/t,z/t; slope p/s, intercept b/s. -/
def ceilCell (p b s x L : ℤ) : Prop := s*(L-1) < p*x+b ∧ p*x+b ≤ s*L
def calibrated (M R t : ℤ) : Prop :=
  ∃ p b s x y z : ℤ, 0 < s ∧ s ≤ p ∧ 0 ≤ b ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    t*(1-R) ≤ x ∧ x ≤ t*(1+R) ∧ t*(2-R) ≤ y ∧ y ≤ t*(2+R) ∧
    t*(3-R) ≤ z ∧ z ≤ t*(3+R) ∧
    ceilCell p (b*t) (s*t) x (4*M+3) ∧ ceilCell p (b*t) (s*t) y (8*M+2) ∧
    ceilCell p (b*t) (s*t) z (12*M+3)

end Capacity
