module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace Capacity

section Rank
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The tangent inequality; successive errors differ by a square. -/
theorem tangent_pow (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + (n : K) * (a-b)) * b^n ≤ a^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := K) (n+1))
      (sq_nonneg (a-b))) (pow_nonneg hb n)
    calc
      _ ≤ (a + (n : K) * (a-b)) * b^n * a := by
        rw [pow_succ]
        push_cast at e ⊢
        linarith only [e]
      _ ≤ a^(n+1) * a := mul_le_mul_of_nonneg_right ih ha
      _ = _ := (pow_succ _ _).symm

theorem mean_product {α : Type} (S : Finset α) (x : α → K) (a : K)
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hs : ∑ i ∈ S, x i ≤ (S.card : K)*a) :
    ∏ i ∈ S, x i ≤ a^S.card := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_succ] at hs
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    by_cases h : S = ∅
    · simpa [h] using hs
    have hn : 0 < (S.card : K) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty h))
    let b := (∑ j ∈ S, x j) / (S.card : K)
    have hb : 0 ≤ b := div_nonneg (Finset.sum_nonneg fun j _ => hx j) hn.le
    have he : (S.card : K) * b = ∑ j ∈ S, x j := mul_div_cancel₀ _ hn.ne'
    calc
      _ ≤ x i * b^S.card := mul_le_mul_of_nonneg_left (ih b hb he.ge) (hx i)
      _ ≤ (a + (S.card : K)*(a-b)) * b^S.card :=
        mul_le_mul_of_nonneg_right (by linarith only [hs,he]) (pow_nonneg hb _)
      _ ≤ _ := tangent_pow a b ha hb _

theorem weighted_reciprocal {α : Type} (S : Finset α) (w x : α → K)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 < x i) :
    (∑ i ∈ S, w i)^2 ≤ (∑ i ∈ S, w i * x i) * ∑ i ∈ S, w i / x i := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
  · exact fun i hi => mul_nonneg (hw i hi) (hx i hi).le
  · exact fun i hi => div_nonneg (hw i hi) (hx i hi).le
  · intro i hi
    apply le_of_eq
    have hn := (hx i hi).ne'
    field_simp

theorem harmonic_bound {α : Type} (S : Finset α) (w x : α → K)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 < x i) (hn : ∑ i ∈ S, w i = 1) :
    1 / (∑ i ∈ S, w i * x i) ≤ ∑ i ∈ S, w i / x i := by
  have h := weighted_reciprocal S w x hw hx
  rw [hn, one_pow] at h
  have hpos : 0 < ∑ i ∈ S, w i * x i := by
    have hp := Finset.sum_nonneg (s := S) (fun i hi => mul_nonneg (hw i hi) (hx i hi).le)
    apply lt_of_le_of_ne hp
    intro hz
    rw [← hz, zero_mul] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  rw [div_le_iff₀ hpos, mul_comm]
  exact h

/-- Local loss with positive local absolute values, with no roots or logs. -/
theorem local_rank (q : ℕ) (hq : 0 < q) (x : Fin q → K) (hx : ∀ i, 0 < x i) :
    ((q : K) / ∑ i, x i)^q * ∏ i, x i ≤ 1 := by
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have hp := Finset.sum_pos (s := Finset.univ) (fun i _ => hx i) Finset.univ_nonempty
  have hn : 0 < (q : K) := Nat.cast_pos.mpr hq
  have h := mean_product Finset.univ x ((∑ i, x i)/q)
    (fun i => (hx i).le) (div_nonneg hp.le hn.le) (by
      rw [Finset.card_univ, Fintype.card_fin, mul_div_cancel₀ _ hn.ne'])
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc
    _ ≤ ((q : K) / ∑ i, x i)^q * ((∑ i, x i)/q)^q :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (div_nonneg hn.le hp.le) _)
    _ = 1 := by rw [← mul_pow, div_mul_div_cancel₀ hp.ne', div_self hn.ne', one_pow]

/-- Global product form. H denotes the proposed squared loss bound.
The product formula and the rank inequality supply hprod for H = (F/q)^λ. -/
theorem aggregate_rank {α : Type} (P : Finset α) (q : ℕ) (hq : 0 < q)
    (x : α → Fin q → K) (hx : ∀ p ∈ P, ∀ j, 0 < x p j)
    (H : K) (hh : 0 ≤ H)
    (hprod : 1 ≤ H^q * (∏ p ∈ P, ∏ j, x p j)^2) :
    (∏ p ∈ P, ((q : K) / ∑ j, x p j))^2 ≤ H := by
  let L := ∏ p ∈ P, ((q : K) / ∑ j, x p j)
  let X := ∏ p ∈ P, ∏ j, x p j
  have hp : 0 < X := Finset.prod_pos (fun p h => Finset.prod_pos (fun j _ => hx p h j))
  have hl : 0 ≤ L := Finset.prod_nonneg fun p h =>
    div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (hx p h j).le)
  have b : L^q * X ≤ 1 := by
    unfold L X
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod₀ ?_ (fun p h => local_rank q hq (x p) (hx p h))).trans_eq ?_
    · intro p h
      exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun j _ => (hx p h j).le)) _) (Finset.prod_pos fun j _ => hx p h j).le
    · simp
  have b2 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hl q) hp.le) b 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm q 2, pow_mul, one_pow] at b2
  have c : (L^2)^q ≤ H^q := (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp (b2.trans hprod)
  exact le_of_not_gt fun h => (not_lt_of_ge c) (pow_lt_pow_left₀ h hh hq.ne')

end Rank

end Capacity
