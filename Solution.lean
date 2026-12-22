module

public import Capacity
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section

namespace Capacity

open Real Matrix

/- Spectral extrema. -/

/-- The optimal envelope after the change of variable in the nonmaximal X case. -/
theorem sharpArch (r u : ℝ) (hr : 4*r^2 + r = 1) (hr0 : 0 ≤ r) (hu : 0 ≤ u) :
    num u * den r ^ 2 ≤ num r * den u ^ 2 ∧
    (num u * den r ^ 2 = num r * den u ^ 2 ↔ u = r) ∧
    1600 * num r < 1983 * den r ^ 2 := by
  have h := arch_gap r u hr
  have rpos : 0 < r := by nlinarith
  have hn : 0 < num r := by unfold num; nlinarith
  have hd : 0 < den r := by unfold den; positivity
  have hge : num u * den r ^ 2 ≤ num r * den u ^ 2 := by
    rw [← sub_nonneg, h]
    positivity
  refine ⟨hge, ⟨?_, by rintro rfl; rfl⟩, arch_rational r hr hr0⟩
  intro he
  by_contra hne
  have pos : 0 < (u-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have pos' : 0 < num r * den u ^ 2 - num u * den r ^ 2 := by
    rw [h]
    positivity
  exact (ne_of_lt (sub_pos.mp pos')) he

/-- The ratio is defined on the whole closed interval. Equality determines the parameter. -/
theorem root_product (u : ℝ) (hl : 0 ≤ u) (hu : u ≤ 1/2) :
    let P := fun v => 64*num v / den v^2
    P u ≤ P root17 ∧ (P u = P root17 ↔ u = root17) ∧ P root17 < 1983/25 := by
  obtain ⟨hr,hc,he⟩ := critical_root
  have hd := den_pos u hl hu
  have hp := den_pos root17 hr.le (by linarith)
  obtain ⟨h,h',hb⟩ := sharpArch _ _ he hr.le hl
  intro P
  unfold P
  rw [div_le_div_iff₀ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity),
      div_lt_iff₀ (by positivity)]
  refine ⟨by linarith only [h], ⟨?_,?_⟩, by linarith only [hb]⟩
  · intro eq
    exact h'.mp (by linarith only [eq])
  · intro eq
    rw [eq]

/-- Optimal coefficient for the *adjustable upper estimate*, not a lower
bound on the cost of the underlying measurements. -/
theorem fee_iff (C : ℝ) :
    (∀ (N : ℕ) (y : ℝ), 1 ≤ N → 1 ≤ y → ∃ (M : ℕ) (Z : ℝ),
      0 < M ∧ 0 < Z ∧ adjustable N M y Z ≤ y^2 + C*((N:ℝ)-1)*y) ↔ coefficient ≤ C := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨N,y,ε,hn,hy,he,hu⟩ := fee_obstruction C hc
    obtain ⟨M,Z,hm,hz,hb⟩ := h N y hn hy
    linarith only [hb,he,hu M Z hm hz]
  · intro h N y hn hy
    obtain ⟨M,Z,hm,hz,hb⟩ := fee_upper N y hn (by linarith)
    refine ⟨M,Z,hm,hz,hb.trans ?_⟩
    have hN : 0 ≤ (N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hN) (by linarith))

/-- The maximizer of the nonmaximal-cover root product parametrizes the
optimal uniform coefficient of the adjustable conjugate-window estimate.
No choice of an adelic field, chart or order profile enters this implication. -/
theorem shared_optimizer (r C : ℝ) (hr : 0 ≤ r) (_hr' : r ≤ 1/2)
    (hmax : ∀ u : ℝ, 0 ≤ u → u ≤ 1/2 → num u * den r^2 ≤ num r * den u^2) :
    (∀ (N : ℕ) (y : ℝ), 1 ≤ N → 1 ≤ y → ∃ (M : ℕ) (Z : ℝ),
      0 < M ∧ 0 < Z ∧ adjustable N M y Z ≤ y^2 + C*((N:ℝ)-1)*y) ↔
      √(7+12*r) * exp (2*r-1/2) ≤ C := by
  rw [fee_iff, maximizer_root r hr hmax]
  unfold coefficient root17
  rw [show 7+12*((√17-1)/8) = (11+3*√17)/2 by ring,
      show 2*((√17-1)/8)-1/2 = (√17-3)/4 by ring]

/- Order-three masses: conditional linear implications. -/

/-- Conditional closure of the two-cover estimates. x,y,z are (517/15000)σ;
two nonempty, coprime supports below the cutoff must be 5 and 7. -/
theorem orderThreeBound (H L x y z : ℝ) (hl : 0.69314718 ≤ L)
    (hx : atom x) (hy : atom y) (hz : atom z)
    (hdis : 0 < y → 0 < z → y < 0.247 → z < 0.247 →
      y+z ≤ 0.368 ∧ (0.201 ≤ y ∨ 0.201 ≤ z))
    (h : comparisons H L x y z) :
    H < 41*L + (x+y+z) * (15000/517) * (5850000/4362877) := by
  by_contra! hh
  have pos (u : ℝ) (hu : atom u) : 0 ≤ u := by rcases hu with hu|hu <;> linarith
  have px := pos x hx
  have py := pos y hy
  have pz := pos z hz
  unfold comparisons at h
  dsimp only at h
  rcases h with ⟨hd,hx'⟩ | ⟨hd,hx'⟩ |
    ⟨A,B,C,e,f,g,hcb,hc,pe,pf,pg,he,hf,hg,u,v,w,hs,hk,ht⟩
  · linarith only [hl, hh, hd, hx']
  · linarith only [hl, hh, hd, hx']
  have h0 : -(0.277)*(x+y+z) ≤ (7187/300000)*(H-41*L) - (625/517)*(x+y+z) := by
    linarith only [hh, px, py, pz]
  obtain ⟨y',z',uy,uz⟩ := charge_elimination A B C x y z e f g _ px py pz hcb he u v w hs hk h0
  obtain ⟨ry,rz⟩ := two_empty y z e f g hy hz hdis pe pf pg he hf hg y' z' uy uz
  have rx : 0.166 ≤ x := by rcases hx with hx|hx <;> linarith only [hx,w,h0,pg,hc,ry,rz]
  rcases ht with hd | ⟨ha,hb⟩ | ha
  · linarith only [hh,hl,rx,ry,rz,hd]
  · have ef : f < 0.0945 := by linarith only [u,v,h0,hb,rx,ry,rz,pe]
    have eg : g < 0.0945 := by linarith only [u,w,h0,hb,rx,ry,rz,pe,hcb]
    have ee := hf.resolve_right ef.ne
    have ez := hg.resolve_right eg.ne
    linarith only [u,h0,rx,ry,rz,he,ee,ez,ha]
  · linarith only [u,h0,rx,ry,rz,pe,ha]

/-- Reuse the support-elimination lemmas with the improved order-three gain. -/
theorem refinedOrderBound (H L x y z : ℝ) (hl : 0.69314718 ≤ L)
    (hx : atom x) (hy : atom y) (hz : atom z)
    (hdis : 0 < y → 0 < z → y < 0.247 → z < 0.247 →
      y+z ≤ 0.368 ∧ (0.201 ≤ y ∨ 0.201 ≤ z))
    (h : refinedComparisons H L x y z) :
    H < 41*L + (x+y+z) * (4687500/161597) * (1828125000/1363465751) := by
  by_contra! hh
  have pos (u : ℝ) (hu : atom u) : 0 ≤ u := by rcases hu with hu|hu <;> linarith
  have px := pos x hx
  have py := pos y hy
  have pz := pos z hz
  unfold refinedComparisons at h
  dsimp only at h
  rcases h with ⟨hd,hx'⟩ | ⟨hd,hx'⟩ |
    ⟨A,B,C,e,f,g,hcb,hc,pe,pf,pg,he,hf,hg,u,v,w,hs,hk,ht⟩
  · linarith only [hl, hh, hd, hx']
  · linarith only [hl, hh, hd, hx']
  have h0 : -(0.277)*(x+y+z) ≤ (7187/300000)*(H-41*L) - (390625/323194)*(x+y+z) := by
    linarith only [hh, px, py, pz]
  obtain ⟨y',z',uy,uz⟩ := charge_elimination A B C x y z e f g _ px py pz hcb he u v w hs hk h0
  obtain ⟨ry,rz⟩ := two_empty y z e f g hy hz hdis pe pf pg he hf hg y' z' uy uz
  have rx : 0.166 ≤ x := by rcases hx with hx|hx <;> linarith only [hx,w,h0,pg,hc,ry,rz]
  rcases ht with hd | ⟨ha,hb⟩ | ha
  · linarith only [hh,hl,rx,ry,rz,hd]
  · have ef : f < 0.0945 := by linarith only [u,v,h0,hb,rx,ry,rz,pe]
    have eg : g < 0.0945 := by linarith only [u,w,h0,hb,rx,ry,rz,pe,hcb]
    have ee := hf.resolve_right ef.ne
    have ez := hg.resolve_right eg.ne
    linarith only [u,h0,rx,ry,rz,he,ee,ez,ha]
  · linarith only [u,h0,rx,ry,rz,pe,ha]

/-- M denotes log P of the selected pair, not the log of its cube.
Dsum and Xpair give the two branches at the switch a = 0.455. -/
theorem refinedPairBound (H L M : ℝ) (hl : 0.69314718 ≤ L) (hm : 0 ≤ M)
    (h : (2*0.17311-1/3)*H < 3*0.03120*M + 0.57908 ∨
         (0.10009736-1/12)*H < M/8 + 0.75453) :
    H < 65*L + (4687500/628651)*M := by
  rcases h with h|h <;> linarith

/- Arbitrary rank and a dyadic specialization. -/

/-- Squared Smith factors d²; s may be squared singular values or
Gram–Schmidt squared lengths of q independent columns. -/
theorem rank_core {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : ℕ) (hq : 0 < q) (s d : Fin q → K) (F : K)
    (hs : ∀ i, 0 ≤ s i)
    (hd : (∏ i, (d i)^2) ≤ ∏ i, s i) (hf : ∑ i, s i ≤ F) :
    (q : K)^q * (∏ i, (d i)^2) ≤ F^q := by
  have hq' : 0 < (q : K) := Nat.cast_pos.mpr hq
  have hf' : 0 ≤ F := (Finset.sum_nonneg fun i _ => hs i).trans hf
  have h : ∑ i, s i ≤ ((Finset.univ : Finset (Fin q)).card : K) * (F/q) := by
    rw [Finset.card_univ, Fintype.card_fin, mul_div_cancel₀ _ hq'.ne']
    exact hf
  have p := mean_product _ s _ hs (div_nonneg hf' hq'.le) h
  rw [Finset.card_univ, Fintype.card_fin, div_pow] at p
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos hq' q)).mp (hd.trans p)

/-- Constant s is sharp when both premise inequalities are equalities. -/
theorem rank_sharp {K : Type} [Field K]
    (q : ℕ) (s d : Fin q → K) (a F : K)
    (hs : ∀ i, s i = a) (hd : (∏ i, (d i)^2) = ∏ i, s i) (hf : ∑ i, s i = F) :
    (q : K)^q * (∏ i, (d i)^2) = F^q := by
  rw [hd, ← hf]
  simp [hs, Finset.prod_const, nsmul_eq_mul, mul_pow]

/-- No analytic power machinery is needed: instantiate scale with the
monotone map u ↦ u^λ on nonnegatives. x is the matrix of positive local
factors at the finite set P of bad places. hpf is the squared product formula. -/
theorem smith_loss {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : Type} (P : Finset α) (q : ℕ) (hq : 0 < q)
    (s d : Fin q → K) (F : K) (hs : ∀ i, 0 ≤ s i)
    (hd : (∏ i, (d i)^2) ≤ ∏ i, s i) (hf : ∑ i, s i ≤ F)
    (scale : K → K)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ scale a)
    (hmono : ∀ a b, 0 ≤ a → a ≤ b → scale a ≤ scale b)
    (hpow : ∀ a, 0 ≤ a → scale (a^q) = (scale a)^q)
    (x : α → Fin q → K) (hx : ∀ p ∈ P, ∀ j, 0 < x p j)
    (hpf : scale (∏ j, (d j)^2) * (∏ p ∈ P, ∏ j, x p j)^2 = 1) :
    (∏ p ∈ P, ((q : K) / ∑ j, x p j))^2 ≤ scale (F/q) := by
  have hn : 0 < (q : K) := Nat.cast_pos.mpr hq
  have hn' : 0 ≤ F / q := div_nonneg ((Finset.sum_nonneg fun i _ => hs i).trans hf) hn.le
  have h : (∏ j, (d j)^2) ≤ (F/q)^q := by
    rw [div_pow, le_div_iff₀ (pow_pos hn q), mul_comm]
    exact rank_core q hq s d F hs hd hf
  refine aggregate_rank P q hq x hx _ (hpos _ hn') ?_
  have h' := hmono _ _ (Finset.prod_nonneg fun i _ => sq_nonneg _) h
  rw [hpow _ hn'] at h'
  exact hpf.symm.le.trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _))

/-- The Frobenius budget of a dyadic cut has a lower bound from the full minor.
The two inequalities on s are the determinant and energy inputs, not a choice of basis. -/
theorem dyadicCapacity (n k f : ℕ) (hn : 0 < n) (hk : 0 < k)
    (M : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℝ) (F : ℝ)
    (hs : ∀ i, 0 ≤ s i) (hf : ∑ i, s i ≤ F) :
    let Z := (2:ℤ)^f • ((1 : Matrix (Fin n) (Fin n) ℤ) - (2:ℤ)^k • M)
    (Z.det : ℝ)^2 ≤ ∏ i, s i →
    (((2:ℝ)^f)^n)^2 ≤ (Z.det : ℝ)^2 ∧ (n:ℝ)^n * (Z.det : ℝ)^2 ≤ F^n := by
  intro Z hd
  let B : Matrix (Fin n) (Fin n) ℤ := 1 - (2:ℤ)^k • M
  have hb : B.det ≠ 0 := by
    apply shared_minor 0 k hk B M
    intro i j
    change |(2:ℤ)^0 * (1 : Matrix (Fin n) (Fin n) ℤ) i j -
      (((1 : Matrix (Fin n) (Fin n) ℤ) i j - (2:ℤ)^k * M i j)
        + (2:ℤ)^0 * 2^k * M i j)| < 1
    simp
  constructor
  · have hh : 1 ≤ B.det^2 := by have := sq_pos_of_ne_zero hb; omega
    have hh' : (1:ℝ) ≤ (B.det:ℝ)^2 := by exact_mod_cast hh
    change _ ≤ (((((2:ℤ)^f) • B).det : ℤ) : ℝ)^2
    rw [Matrix.det_smul, Fintype.card_fin, Int.cast_mul, Int.cast_pow, Int.cast_pow,
        Int.cast_ofNat, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) hh'
  · let i : Fin n := ⟨0,hn⟩
    let d : Fin n → ℝ := fun j => if j = i then (Z.det:ℝ) else 1
    have prod : (∏ j, (d j)^2) = (Z.det:ℝ)^2 := by
      rw [Finset.prod_eq_single i]
      · simp [d]
      · intro j _ h
        simp [d,h]
      · simp
    rw [← prod] at hd ⊢
    exact rank_core n hn s d F hs hd hf

/- Integral cuts and central layers. -/

theorem width_min (a b c : ℤ) (ha : 0 ≤ a) (hbc : b ≤ c) :
    (∀ h : ℤ, 0 ≤ h → h ≤ a → width a b c ≤ cut a b c h) ∧
    ∃ h : ℤ, 0 ≤ h ∧ h ≤ a ∧ width a b c = cut a b c h := by
  let d := a+b-c
  unfold width cut
  by_cases hd : 0 ≤ d
  · rw [max_eq_right hd]
    dsimp only [d]
    constructor
    · intro h _ _
      have hh : 4*(a*b-((a-h)*(b-h)+c*h)) ≤ (a+b-c)^2 := by
        nlinarith only [sq_nonneg (a+b-c-2*h)]
      omega
    · let h := d/2
      have he : a+b-c = 2*h ∨ a+b-c = 2*h+1 := by unfold h d; omega
      refine ⟨h, by omega, by omega, ?_⟩
      have hh : a*b-((a-h)*(b-h)+c*h) = (a+b-c)*h-h^2 := by ring
      rcases he with h0|h1
      · rw [h0] at hh ⊢
        have h2 : (2*h)^2 = 4*(2*h*h-h^2) := by ring
        omega
      · rw [h1] at hh ⊢
        have h2 : (2*h+1)^2 = 4*((2*h+1)*h-h^2)+1 := by ring
        omega
  · rw [max_eq_left (le_of_not_ge hd)]
    constructor
    · intro h hh _
      have hv : 0 ≤ h*(c-a-b+h) := mul_nonneg hh (by unfold d at hd; omega)
      norm_num
      linarith
    · exact ⟨0,le_rfl,ha,by norm_num⟩

/-- Exact central-layer cardinality of an a by b by c box. For each pair
(i,j), there is precisely one third index when i+j ≤ t < i+j+c. -/
theorem layer_count (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    let t := (a+b+c-3)/2
    (((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        if i+j ≤ t ∧ t < i+j+c then 1 else 0) : ℕ) : ℤ) = width a b c := by
  intro t
  let l := t+1-c
  let r := a+b-2-t
  have hl : l ≤ a := by unfold l t; omega
  have hr : r ≤ a := by unfold r t; omega
  let U (i j : ℕ) := if i+j < l then 1 else 0
  let V (i j : ℕ) := if i+j < r then 1 else 0
  let W (i j : ℕ) := if i+j ≤ t ∧ t < i+j+c then 1 else 0
  let total (f : ℕ → ℕ → ℕ) := ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f i j
  have lt : 2*total U = l*(l+1) := corner_count a b l hl (hl.trans hab)
  have rt : 2*total V = r*(r+1) := corner_count a b r hr (hr.trans hab)
  have count : total W + total U + total V = a*b := by
    have reflV : total V = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, V (a-1-i) (b-1-j) := by
      unfold total
      conv_lhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_range_reflect]
    rw [reflV]
    unfold total
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    have line (i : ℕ) (hi : i ∈ Finset.range a) :
        (∑ j ∈ Finset.range b, W i j) + (∑ j ∈ Finset.range b, U i j) +
          (∑ j ∈ Finset.range b, V (a-1-i) (b-1-j)) = b := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      rw [Finset.sum_congr (g := fun _ => 1) rfl (by
        intro j hj
        simp only [Finset.mem_range] at hi hj
        unfold W U V l r
        split_ifs <;> omega)]
      simp
    rw [Finset.sum_congr rfl line]
    simp
  have lost : (l:ℤ)*(l+1) + (r:ℤ)*(r+1) =
      2 * ((max 0 ((a:ℤ)+b-c))^2/4) := by
    have casesD : (l = 0 ∧ r = 0 ∧ (a:ℤ)+b-c ≤ 0) ∨
        ((l:ℤ) = r-1 ∧ (a:ℤ)+b-c = 2*r) ∨
        ((l:ℤ) = r ∧ (a:ℤ)+b-c = 2*r+1) := by unfold l r t; omega
    rcases casesD with ⟨u,v,h⟩|⟨u,h⟩|⟨u,h⟩
    · rw [max_eq_left h,u,v]; norm_num
    · rw [h,max_eq_right (by omega),u,show (2*(r:ℤ))^2 = 4*r^2 by ring,
        Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
      ring
    · rw [h,max_eq_right (by omega),u]
      have hh : (2*(r:ℤ)+1)^2/4 = (r:ℤ)*(r+1) := by
        rw [show (2*(r:ℤ)+1)^2 = 4*(r*(r+1):ℤ)+1 by ring]
        omega
      rw [hh]
      ring
  change ((total W : ℕ) : ℤ) = _
  have ht : 2*(total W : ℤ)+(l:ℤ)*(l+1)+(r:ℤ)*(r+1) = 2*(a:ℤ)*b := by
    exact_mod_cast (show 2*total W+l*(l+1)+r*(r+1)=2*a*b by
      rw [← lt,← rt, mul_assoc]
      omega)
  unfold width
  linarith

/-- The arithmetic implication of the dimension constraints, before any
geometric argument supplying them. -/
theorem deletion_bound (a b c cost : ℤ) (n : ℕ) (ha : 0 ≤ a) (hbc : b ≤ c)
    (hc : 0 ≤ cost) (h : ∀ k : ℤ, 0 ≤ k → k ≤ a → 2^n - cost ≤ cut a b c k) :
    max 0 (2^n - width a b c) ≤ cost := by
  obtain ⟨k,hk,hu,he⟩ := (width_min a b c ha hbc).2
  rw [he]
  exact max_le hc (by linarith [h k hk hu])

/-- The least nonnegative cost allowed by the cut inequalities, with a matching
subset of the middle layer. No geometric dimension theorem is built in. -/
theorem triangle_cost (a b c n : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    let D : ℤ := 2^n
    let price := max 0 (D - width a b c)
    IsLeast {C : ℤ | 0 ≤ C ∧ ∀ h : ℤ, 0 ≤ h → h ≤ a → D-C ≤ cut a b c h} price ∧
    ∃ T ⊆ middle a b c, (T.card : ℤ) + price = D := by
  intro D price
  have hsize : ((middle a b c).card : ℤ) = width a b c := by
    rw [← layer_count a b c ha hab hbc]
    unfold middle
    simp only
    congr 1
    rw [Finset.card_filter, Finset.sum_product]
  have h₀ : (0:ℤ) ≤ a := by positivity
  have hc : (b:ℤ) ≤ c := by exact_mod_cast hbc
  have hD : 0 ≤ D := by unfold D; positivity
  have hN : 0 ≤ width a b c := by rw [← hsize]; positivity
  have hpos : 0 ≤ price := le_max_left _ _
  have hcap : D-price ≤ width a b c := by unfold price; omega
  refine ⟨⟨⟨hpos,fun h hl hu => hcap.trans ((width_min a b c h₀ hc).1 h hl hu)⟩,?_⟩,?_⟩
  · rintro C ⟨h₁,h₂⟩
    exact deletion_bound a b c C n h₀ hc h₁ h₂
  · have hle : (D-price).toNat ≤ (middle a b c).card := by omega
    obtain ⟨T,hs,ht⟩ := Finset.exists_subset_card_eq hle
    refine ⟨T,hs,?_⟩
    unfold price at *
    omega

/-- Three incident wire pairs. The sum of their local exponents vanishes exactly
when the labels agree. Otherwise a full factor of the precision remains. -/
theorem triangle_route (i j k i' j' t q : ℤ) (hq : 0 < q)
    (hi : i'+j+k = t) (hj : i+j'+k = t) :
    let E := q*(j+k-t)^2 + q*(i^2+2*i*(k-t)) + q*(2*i*j)
    (E = 0 ↔ i' = i ∧ j' = j) ∧ (E = 0 ∨ q ≤ E) := by
  intro E
  have he : E = q*(i+j+k-t)^2 := route_square i j k t q
  by_cases h : i+j+k-t = 0
  · have h0 : E = 0 := by rw [he,h]; ring
    exact ⟨iff_of_true h0 ⟨by omega,by omega⟩,.inl h0⟩
  · have hp : 0 < (i+j+k-t)^2 := sq_pos_of_ne_zero h
    have hle : q ≤ E := by
      rw [he]
      exact le_mul_of_one_le_right hq.le (by omega)
    exact ⟨iff_of_false (by omega) (by omega),.inr hle⟩

/- Rank-one staircase and its error. -/

theorem staircase_rank_one (m q : ℕ) (hm : 2 ≤ m) :
    stairs m q = (Matrix.of (fun (i : Fin m) (_ : Fin 1) => (2:ℤ)^(i.val*q))) *
      (Matrix.of (fun (_ : Fin 1) (j : Fin m) => (2:ℤ)^((m-1-j.val)*q))) ∧
    stairs m q ≠ 0 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp only [stairs, Matrix.of_apply, ← pow_add, ← Nat.add_mul]
    congr 2
    omega
  · let i : Fin m := ⟨0, by omega⟩
    intro h
    have hh := stair_diagonal m q i
    rw [h, Matrix.zero_apply] at hh
    exact (pow_pos (by decide : (0:ℤ) < 2) ((m-1)*q)).ne hh

theorem stair_split {m q : ℕ} (i j : Fin m) :
    ∃ g : ℤ, (if i = j then stairScale m q else 0) =
      stairs m q i j + stairScale m q * 2^q * g + stairError q i j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨0, by simp [stairError, h, h.ne]⟩
  · subst j
    exact ⟨0, by simp [stairError, stair_diagonal]⟩
  · obtain ⟨k,hk⟩ := stair_lower (q:=q) i j h
    exact ⟨-k, by simp [stairError, hk, h.not_gt, h.ne']⟩

/-- Cross-multiplied form of relative squared Frobenius error < m / 4^q.
    The tensor is zero off j=k, so precisely these m² entries remain. -/
theorem staircase_frobenius (m q : ℕ) (hm : 2 ≤ m) :
    (4:ℤ)^q * (∑ i : Fin m, ∑ j : Fin m, (stairError q i j)^2) <
      (m:ℤ) * m * (stairScale m q)^2 := by
  have hs : 0 < stairScale m q := pow_pos (by decide) _
  have hp : 0 < (2:ℤ)^q := pow_pos (by decide) _
  have bound (i j : Fin m) : (4:ℤ)^q * (stairError q i j)^2 ≤ (stairScale m q)^2 := by
    by_cases h : i < j
    · have hh := (stair_upper (q:=q) i j h).2.1
      have e : (2:ℤ)^q * 2^((m-2)*q) = stairScale m q := by
        rw [mul_comm, ← pow_add, stairScale, show (m-2)*q+q = (m-2+1)*q by ring,
          show m-2+1=m-1 by omega]
      have hl := mul_le_mul_of_nonneg_left hh hp.le
      rw [e] at hl
      simp only [stairError, h, ↓reduceIte, neg_sq]
      rw [show (4:ℤ) = 2^2 by decide, ← pow_mul, Nat.mul_comm 2 q, pow_mul, ← mul_pow]
      exact (sq_le_sq₀ (mul_pos hp (stair_upper i j h).1).le hs.le).mpr hl
    · simpa [stairError, h] using sq_nonneg (stairScale m q)
  have hrow (i : Fin m) : (4:ℤ)^q * (∑ j : Fin m, (stairError q i j)^2) <
      ∑ _j : Fin m, (stairScale m q)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum (fun j _ => bound i j)
    exact ⟨i, Finset.mem_univ i, by simpa [stairError] using pow_pos hs 2⟩
  rw [Finset.mul_sum]
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simpa [mul_assoc] using Finset.sum_lt_sum_of_nonempty hn (fun i _ => hrow i)

/- Newton data and quotient commutators. -/

/-- Exact fixed-ring variation, arbitrary degree and precision. -/
theorem newton_variation (p k t n : ℕ) (c : ℕ → ZMod (p^k)) :
    (∀ x, deep p k t (newton n c x - newton n c 0)) ↔
    ∀ j, 1 ≤ j → j ≤ n → deep p k t ((j.factorial : ZMod (p^k)) * c j) := by
  cases n with
  | zero =>
    constructor
    · intro _ j h1 h0
      omega
    · intro _ x
      exact ⟨0, by simp [newton, falling]⟩
  | succ n =>
    rw [deep_step, delta_newton, newton_all]
    constructor
    · intro h j hj hn
      cases j with
      | zero => omega
      | succ j => simpa only [factorial_step] using h j (by omega)
    · intro h j hj
      rw [factorial_step]
      exact h _ (by omega) (by omega)

/-- An observation defined by a ring projection. The whole commutator
is invisible, yet pointwise different somewhere, iff the Newton data
vanish downstairs but at least one factorial-weighted coefficient survives. -/
theorem newton_holonomy (p k t n : ℕ) (ht : t ≤ k)
    (F G : ZMod (p^k) → ZMod (p^k)) (c : ℕ → ZMod (p^k))
    (h : ∀ x, F (G x) - G (F x) = newton n c x) :
    let π := ZMod.castHom (pow_dvd_pow p ht) (ZMod (p^t))
    ((∀ x, π (F (G x)) = π (G (F x))) ∧
      ∃ x, ∀ b : ZMod (p^t) → ZMod (p^k),
        (F (G x) - b (π (F (G x)))) - (G (F x) - b (π (G (F x)))) ≠ 0) ↔
    (∀ j ≤ n, deep p k t ((j.factorial : ZMod (p^k)) * c j)) ∧
      ∃ j ≤ n, (j.factorial : ZMod (p^k)) * c j ≠ 0 := by
  intro π
  have hp (v : ZMod (p^k)) : π v = 0 ↔ deep p k t v := by
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective v
    constructor
    · intro hv
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
      obtain ⟨a,ha⟩ := hv
      exact ⟨a, by rw [ha, Int.cast_mul, Int.cast_natCast, Nat.cast_pow]⟩
    · rintro ⟨a,ha⟩
      rw [ha, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have h0 : (∀ x, π (F (G x)) = π (G (F x))) ↔
      ∀ j ≤ n, deep p k t ((j.factorial : ZMod (p^k)) * c j) := by
    rw [← newton_all]
    exact forall_congr' fun x => by rw [← sub_eq_zero, ← map_sub, hp, h]
  have hn : (∃ x, newton n c x ≠ 0) ↔ ∃ j ≤ n, (j.factorial : ZMod (p^k)) * c j ≠ 0 := by
    have he := newton_all (p:=p) (k:=k) (t:=k) n c
    have hd (v : ZMod (p^k)) : deep p k k v ↔ v = 0 := by
      simp [deep, ← Nat.cast_pow]
    simp_rw [hd] at he
    have hh := not_congr he
    push Not at hh
    exact hh
  rw [← h0, ← hn]
  refine and_congr_right fun hu => exists_congr fun x => ?_
  simp only [hu x, sub_sub_sub_cancel_right, h, forall_const]

/-- Fibre separation, not injectivity of the observation, is needed to detect the defect. -/
theorem quotientHolonomy {S Q V : Type*} [AddCommGroup Q] [AddCommGroup V]
    (π : S → Q) (k : S → V) (F G : S → S) (f g : Q → Q)
    (hf : ∀ y, π (F y) = f (π y)) (hg : ∀ y, π (G y) = g (π y))
    (hc : Function.Commute f g) (hk : ∀ y z, π y = π z → k y = k z → y = z)
    (x : S) (hn : F (G x) ≠ G (F x)) (b : Q → V) :
    let r := fun y => k y - b (π y)
    π (F (G x)) - π (G (F x)) = 0 ∧
    r (F (G x)) - r (G (F x)) = k (F (G x)) - k (G (F x)) ∧
    r (F (G x)) - r (G (F x)) ≠ 0 := by
  have h : π (F (G x)) = π (G (F x)) := by
    calc
      _ = f (g (π x)) := by rw [hf, hg]
      _ = g (f (π x)) := hc _
      _ = _ := by rw [hg, hf]
  exact ⟨sub_eq_zero.mpr h, gauge_difference π k b _ _ h,
    (path_separation π k b _ _ hk h).mpr hn⟩

/-- For arbitrary quantizers with a canonical lower representative,
the lost remainder belongs to the cap, not generally to the input. -/
theorem interior_cap {Q : Type*} (P : ℕ → ℕ) (π : ℕ → Q) (hm : Monotone P)
    (hi : ∀ a, P (P a) = P a) (hp : ∀ a, P a ≤ a) (hq : ∀ a, π (P a) = π a)
    (x c : ℕ) :
    let u := min (P x) c
    let v := P (min x c)
    π u = π v ∧ v ≤ u ∧ u - v = if c < P x then c - P c else 0 := by
  intro u v
  have h : P u = v := cap_absorb P hm hi x c
  refine ⟨by rw [← h, hq], h ▸ hp u, ?_⟩
  unfold u v
  split
  next hlt =>
    rw [min_eq_right hlt.le, min_eq_right (hlt.le.trans (hp x))]
  next hge =>
    have he := le_of_not_gt hge
    have hmin : P x ≤ P c := by simpa only [hi] using hm he
    rw [hm.map_min, min_eq_left he, min_eq_left hmin, Nat.sub_self]

/-- The floor projection and upper clamp commute after observation, with this exact residual. -/
theorem floorClamp (d c n : ℕ) (hd : 0 < d) :
    let u := min (snap d n) c
    let v := snap d (min n c)
    u / d = v / d ∧ v ≤ u ∧ u - v = if c < snap d n then c % d else 0 := by
  intro u v
  have he : v + (if c < snap d n then c % d else 0) = u := clamp_gap d c n hd
  refine ⟨?_, by omega, by omega⟩
  unfold u v
  rw [clamp_div, snap_div _ _ hd, snap_div _ _ hd, clamp_div]

/- Integral and rational latent inputs. -/

/-- The converse uses the endpoint secant slope, not an optimization routine.
The intercept and latent inputs here range over all reals. -/
theorem helly_exact (q R U V W L M N : ℝ) (hq : 0 < q) (hR : 0 ≤ R)
    (hw : U < W) (hl : q ≤ M-L) (hm : q ≤ N-M) :
    (∃ a b, 0 < a ∧ Fits a b q R U L ∧ Fits a b q R V M ∧ Fits a b q R W N) ↔
    |(V-U)*(N-M)-(W-V)*(M-L)| < q*(W-U)+2*R*(N-L) := by
  constructor
  · rintro ⟨a,b,ha,h,k,j⟩
    exact helly_radius _ _ _ _ _ _ _ _ _ _ ha hq hl hm h k j
  · intro h
    let a := (N-L)/(W-U)
    let d := a*(V-U)-(M-L)
    have ha : 0 < a := div_pos (by linarith) (by linarith)
    have ha' : a*(W-U)=N-L := div_mul_cancel₀ _ (by linarith)
    have hid : d*(W-U) = (V-U)*(N-M)-(W-V)*(M-L) := by
      unfold d
      linear_combination (V-U)*ha'
    have mag : |d| < q+2*a*R := by
      apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hw)).mp
      rw [← abs_of_pos (sub_pos.mpr hw),← abs_mul, hid,abs_of_pos (sub_pos.mpr hw)]
      linarith only [h,congrArg (fun t => R*t) ha']
    have step : ∃ e, -R ≤ e ∧ e ≤ R ∧ |d-2*a*e| < q := by
      obtain ⟨hd,hd'⟩ := abs_lt.mp mag
      by_cases h₁ : d < -(2*a*R)
      · exact ⟨-R,le_rfl,by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
      by_cases h₂ : 2*a*R < d
      · exact ⟨R,by linarith,le_rfl,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
      have hp : 0 < 2*a := by linarith
      refine ⟨d/(2*a),(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith),?_⟩
      rw [mul_div_cancel₀ _ hp.ne',sub_self,abs_zero]
      exact hq
    obtain ⟨e,lo,hi,ht⟩ := step
    let b := L-a*(U+e)-max (d-2*a*e) 0
    have h₀ : 0 ≤ max (d-2*a*e) 0 := le_max_right _ _
    have h₁ : max (d-2*a*e) 0 < q := max_lt (abs_lt.mp ht).2 hq
    have h₂ : d-2*a*e ≤ max (d-2*a*e) 0 := le_max_left _ _
    have h₃ : max (d-2*a*e) 0 < d-2*a*e+q := max_lt (by linarith) (by linarith [(abs_lt.mp ht).1])
    have hu : a*(U+e)+b = L-max (d-2*a*e) 0 := by unfold b; ring
    have hv : a*(V-e)+b = M+(d-2*a*e)-max (d-2*a*e) 0 := by unfold b d; ring
    have hn : a*(W+e)+b = N-max (d-2*a*e) 0 := by linarith only [hu,ha']
    refine ⟨a,b,ha,⟨U+e,?_,?_,?_,?_⟩,⟨V-e,?_,?_,?_,?_⟩,⟨W+e,?_,?_,?_,?_⟩⟩ <;>
      linarith only [lo,hi,h₀,h₁,h₂,h₃,hu,hv,hn]

/-- The exact radius test for every fixed latent grid denominator. -/
theorem calibration_grid (M R t : ℤ) (hm : 2 ≤ M) (ht : 0 < t) :
    calibrated M R t ↔ 1 ≤ R ∧ 2*M+1 ≤ (3+R)*t := by
  exact ⟨grid_necessary M R t hm ht,fun h => grid_sufficient M R t hm ht h.1 h.2⟩

/-- Integer latent coordinates require unboundedly more room than rational ones. -/
theorem calibration_gap (M R : ℤ) (hm : 2 ≤ M) :
    (calibrated M R 1 ↔ 2*M-2 ≤ R) ∧ ((∃ t, 0 < t ∧ calibrated M R t) ↔ 1 ≤ R) := by
  constructor
  · rw [calibration_grid M R 1 hm (by decide),mul_one]
    omega
  · constructor
    · rintro ⟨t,ht,h⟩
      exact ((calibration_grid M R t hm ht).mp h).1
    · intro h
      exact ⟨M,by omega,(calibration_grid M R M hm (by omega)).mpr
        ⟨h,by nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ M by omega)]⟩⟩

end Capacity
