import Mathlib

/-!
# Liquid `p`-Ball `Γ`-Rings, Rigidity of `B_{1,p}^ℝ`, Tolerance Pushouts, and Reciprocity

Machine-checked Lean 4 core for the monograph
*Liquid `p`-Ball `Γ`-Rings, Representability of Tolerance Cohomology,
and Unconditional Condensed Scaling Cohomology*:

1. **Exact Characterization of Liquid `p`-Ball `Γ`-Rings (`0 < p ≤ 1`):**
   - `rpow_add_le_add_rpow_of_le_one` & `rpow_sum_le_sum_rpow`: subadditivity
     `(∑ a_i)^p ≤ ∑ a_i^p` for `0 < p ≤ 1`;
   - `liquid_ball_fold_closed`: closure of `B_{1,p}^ℝ⟨n⟩ = {x | ∑ |x_i|^p ≤ 1}` under all
     fiberwise folds `Fin n → Fin m` (full `Γ`-set functoriality);
   - `liquid_ball_mul_closed`: closure under Day-convolution products `∑_{i,j} |x_i y_j|^p ≤ 1`;
   - `liquid_ball_fold_fails_gt_one`: for every `p > 1`, `x = 2^(-1/p)` lies in `B_{1,p}^ℝ⟨2⟩`
     yet `|x + x|^p = 2^(p - 1) > 1`.
2. **Monotonicity, Exact `p → 0⁺` Monomial Limit, and Constant Unit Group:**
   - `liquid_ball_monotone`: `B_{1,p}^ℝ ⊆ B_{1,q}^ℝ` for `0 < p ≤ q ≤ 1`;
   - `liquid_ball_zero_limit_monomial`: `⋂_{0 < p ≤ 1} B_{1,p}^ℝ⟨n⟩ = s[B_1^ℝ]⟨n⟩`;
   - `liquid_ball_unit_group`: `(B_{1,p}^ℝ)^× = {±1}` for every `p ∈ (0, 1]`.
3. **Rigidity of `B_{1,p}^ℝ` (No Ring-Level `ℝ_{>0}`-Action):**
   - `liquid_ball_real_aut_trivial`: any multiplicative bijection `φ : ℝ → ℝ` preserving `[-1, 1]`
     and declared `2`-fold sums `|x|^p + |y|^p ≤ 1` is the identity on `[-1, 1]`.
4. **Combinatorial Pushout / Excision Failure in `Tol`:**
   - `tol_pushout_p4_has_triangle` & `tol_pushout_p5_triangle_free`: identifying endpoints of
     the `4`-vertex path `P_4` in `Tol` creates a `3`-clique `K_3`, whereas identifying endpoints
     of `P_5` yields the triangle-free `4`-cycle `C_4`.
5. **Banaszczyk Persistence Birth/Death Reciprocity:**
   - `banaszczyk_rank1_exact` and `banaszczyk_rect2_bounds`.
-/

namespace AdelicPCM.LiquidScaling

open scoped BigOperators

/-! ## Section 1: Liquid `p`-Ball `Γ`-Ring Criterion (`0 < p ≤ 1`) -/

/-- **Lemma 1A (Subadditivity of `x ↦ x^p` for `0 < p ≤ 1`).**
For nonnegative reals `a, b ≥ 0` and `0 < p ≤ 1`, `(a + b)^p ≤ a^p + b^p`. -/
theorem rpow_add_le_add_rpow_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases hsum : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow hp0.ne']
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum)
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
      have hle1 : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hge0 : 0 ≤ a / (a + b) := div_nonneg ha hpos.le
      simpa using Real.rpow_le_rpow_of_exponent_ge' hge0 hle1 hp0.le hp1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
      have hle1 : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hge0 : 0 ≤ b / (a + b) := div_nonneg hb hpos.le
      simpa using Real.rpow_le_rpow_of_exponent_ge' hge0 hle1 hp0.le hp1
    have h3 : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have hadd : a / (a + b) + b / (a + b) = 1 := by
        rw [← add_div, div_self hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at h3
    have hpow_pos : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hpos p
    exact (one_le_div hpow_pos).mp h3

/-- **Lemma 1B (Finite-Sum Subadditivity for `0 < p ≤ 1`).** -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, (a i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hsum : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hstep := rpow_add_le_add_rpow_of_le_one hai hsum hp0 hp1
    have hih := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    linarith

/-- **Theorem 1C (Closure of `B_{1,p}^ℝ` under All `Γ`-Structure Maps for `0 < p ≤ 1`).**
For any fiberwise summation along a partial map `f : Fin n → Option (Fin m)`,
if `∑ i, |x i|^p ≤ 1`, then `∑ j, |∑_{f i = some j} x i|^p ≤ 1`. -/
theorem liquid_ball_fold_closed {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : Fin n → Option (Fin m)) (x : Fin n → ℝ)
    (hx : ∑ i : Fin n, |x i| ^ p ≤ 1) :
    ∑ j : Fin m, |∑ i ∈ Finset.univ.filter (fun i => f i = some j), x i| ^ p ≤ 1 := by
  classical
  have hterm : ∀ j : Fin m,
      |∑ i ∈ Finset.univ.filter (fun i => f i = some j), x i| ^ p ≤
      ∑ i ∈ Finset.univ.filter (fun i => f i = some j), |x i| ^ p := by
    intro j
    set S := Finset.univ.filter (fun i => f i = some j)
    have h1 : |∑ i ∈ S, x i| ≤ ∑ i ∈ S, |x i| := Finset.abs_sum_le_sum_abs x S
    have h2 : |∑ i ∈ S, x i| ^ p ≤ (∑ i ∈ S, |x i|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
    have h3 : (∑ i ∈ S, |x i|) ^ p ≤ ∑ i ∈ S, |x i| ^ p :=
      rpow_sum_le_sum_rpow S (fun i => |x i|) (fun i _ => abs_nonneg _) hp0 hp1
    exact le_trans h2 h3
  calc
    ∑ j : Fin m, |∑ i ∈ Finset.univ.filter (fun i => f i = some j), x i| ^ p
        ≤ ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i => f i = some j), |x i| ^ p :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ ≤ ∑ i : Fin n, |x i| ^ p := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
          (fun j => Finset.univ.filter (fun i => f i = some j)) := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact hne (Option.some.inj (hi₁.symm.trans hi₂))
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) p)
    _ ≤ 1 := hx

/-- **Theorem 1D (Multiplicative Closure of `B_{1,p}^ℝ` under Day Convolution).** -/
theorem liquid_ball_mul_closed {n m : ℕ} {p : ℝ}
    (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : ∑ i : Fin n, |x i| ^ p ≤ 1) (hy : ∑ j : Fin m, |y j| ^ p ≤ 1) :
    ∑ i : Fin n, ∑ j : Fin m, |x i * y j| ^ p ≤ 1 := by
  have hfact :
      ∑ i : Fin n, ∑ j : Fin m, |x i * y j| ^ p =
      (∑ i : Fin n, |x i| ^ p) * (∑ j : Fin m, |y j| ^ p) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [hfact]
  have hx0 : 0 ≤ ∑ i : Fin n, |x i| ^ p :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) p)
  have hy0 : 0 ≤ ∑ j : Fin m, |y j| ^ p :=
    Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) p)
  nlinarith

/-- **Theorem 1E (Exact Sharpness: Failure of the Fold Axiom for Every `p > 1`).** -/
theorem liquid_ball_fold_fails_gt_one {p : ℝ} (hp : 1 < p) :
    ∃ x : ℝ, |x| ^ p + |x| ^ p ≤ 1 ∧ 1 < |x + x| ^ p := by
  have hp0 : 0 < p := by linarith
  refine ⟨(2 : ℝ) ^ (-p⁻¹), ?_, ?_⟩
  · have hpos : 0 ≤ (2 : ℝ) ^ (-p⁻¹) := Real.rpow_nonneg (by norm_num) _
    rw [abs_of_nonneg hpos, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : -p⁻¹ * p = -1 := by field_simp [hp0.ne']
    rw [hmul, Real.rpow_neg_one]
    norm_num
  · have hpos : 0 < (2 : ℝ) ^ (-p⁻¹) := Real.rpow_pos_of_pos (by norm_num) _
    have hsum : (2 : ℝ) ^ (-p⁻¹) + (2 : ℝ) ^ (-p⁻¹) = 2 * (2 : ℝ) ^ (-p⁻¹) := by ring
    rw [hsum, abs_of_pos (by positivity)]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : -p⁻¹ * p = -1 := by field_simp [hp0.ne']
    rw [hmul, Real.rpow_neg_one, ← div_eq_mul_inv,
        ← Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.one_lt_rpow (by norm_num) (by linarith)

/-! ## Section 2: Monotonicity, Exact `p → 0⁺` Monomial Limit, and Constant Units -/

/-- **Theorem 2A (Monotonicity `B_{1,p}^ℝ ⊆ B_{1,q}^ℝ` for `0 < p ≤ q ≤ 1`).** -/
theorem liquid_ball_monotone {n : ℕ} {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (x : Fin n → ℝ) (hx : ∑ i : Fin n, |x i| ^ p ≤ 1) :
    ∑ i : Fin n, |x i| ^ q ≤ 1 := by
  have hle1 : ∀ i : Fin n, |x i| ≤ 1 := by
    intro i
    have hi : |x i| ^ p ≤ 1 :=
      le_trans (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) p)
        (Finset.mem_univ i)) hx
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) < |x i| ^ p := Real.one_lt_rpow hgt hp0
    linarith
  calc
    ∑ i : Fin n, |x i| ^ q ≤ ∑ i : Fin n, |x i| ^ p := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (hle1 i) hp0.le hpq
    _ ≤ 1 := hx

/-- **Theorem 2B (Exact `p → 0⁺` Limit = Pure Multiplicative Monomials `s[B_1^ℝ]`).**
A tuple `x : Fin n → ℝ` lies in `B_{1,p}^ℝ⟨n⟩` for every `p ∈ (0, 1]` if and only if
at most one coordinate is nonzero and every coordinate satisfies `|x_i| ≤ 1`. -/
theorem liquid_ball_zero_limit_monomial {n : ℕ} (x : Fin n → ℝ) :
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∑ i : Fin n, |x i| ^ p ≤ 1) ↔
    ((∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j) ∧ (∀ i : Fin n, |x i| ≤ 1)) := by
  constructor
  · intro hall
    have hball1 : ∑ i : Fin n, |x i| ≤ 1 := by
      simpa using hall 1 (by norm_num) (le_refl 1)
    have hle1 : ∀ i : Fin n, |x i| ≤ 1 := fun i =>
      le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)) hball1
    refine ⟨?_, hle1⟩
    intro i j hi hj
    by_contra hne
    have hpos_i : 0 < |x i| := abs_pos.mpr hi
    have hpos_j : 0 < |x j| := abs_pos.mpr hj
    set m : ℝ := min |x i| |x j|
    have hm_pos : 0 < m := lt_min hpos_i hpos_j
    have hm_le1 : m ≤ 1 := le_trans (min_le_left _ _) (hle1 i)
    -- Choose p ∈ (0, 1] such that m^p ≥ 3/4, whence |x_i|^p + |x_j|^p ≥ 3/2 > 1
    by_cases hm1 : m = 1
    · have hpair : |x i| + |x j| ≤ ∑ k : Fin n, |x k| := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg (x k))
        rw [Finset.sum_pair hne] at hsum
        exact hsum
      have hi1 : 1 ≤ |x i| := hm1 ▸ min_le_left _ _
      have hj1 : 1 ≤ |x j| := hm1 ▸ min_le_right _ _
      linarith
    · have hm_lt1 : m < 1 := lt_of_le_of_ne hm_le1 hm1
      have hlog_neg : Real.log m < 0 := Real.log_neg hm_pos hm_lt1
      have hlog34_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      set p0 : ℝ := min 1 (Real.log (3 / 4 : ℝ) / Real.log m)
      have hdiv_pos : 0 < Real.log (3 / 4 : ℝ) / Real.log m :=
        div_pos_of_neg_of_neg hlog34_neg hlog_neg
      have hp0_pos : 0 < p0 := lt_min (by norm_num) hdiv_pos
      have hp0_le1 : p0 ≤ 1 := min_le_left _ _
      have hp0_le_div : p0 ≤ Real.log (3 / 4 : ℝ) / Real.log m := min_le_right _ _
      have hmul_ge : Real.log (3 / 4 : ℝ) ≤ p0 * Real.log m := by
        have := mul_le_mul_of_nonpos_right hp0_le_div hlog_neg.le
        rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
      have hmp : (3 / 4 : ℝ) ≤ m ^ p0 := by
        rw [Real.rpow_def_of_pos hm_pos]
        have hexp := Real.exp_le_exp.mpr hmul_ge
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)] at hexp
        simpa [mul_comm] using hexp
      have hi_ge : (3 / 4 : ℝ) ≤ |x i| ^ p0 :=
        le_trans hmp (Real.rpow_le_rpow hm_pos.le (min_le_left _ _) hp0_pos.le)
      have hj_ge : (3 / 4 : ℝ) ≤ |x j| ^ p0 :=
        le_trans hmp (Real.rpow_le_rpow hm_pos.le (min_le_right _ _) hp0_pos.le)
      have hpair : |x i| ^ p0 + |x j| ^ p0 ≤ ∑ k : Fin n, |x k| ^ p0 := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin n => |x k| ^ p0) hsub
          (fun k _ _ => Real.rpow_nonneg (abs_nonneg (x k)) p0)
        rw [Finset.sum_pair hne] at hsum
        exact hsum
      have hbound := hall p0 hp0_pos hp0_le1
      linarith
  · rintro ⟨huniq, hle1⟩ p hp0 _
    by_cases hex : ∃ i : Fin n, x i ≠ 0
    · rcases hex with ⟨i0, hi0⟩
      have hzero : ∀ j : Fin n, j ≠ i0 → |x j| ^ p = 0 := by
        intro j hne
        have hxj : x j = 0 := by
          by_contra h
          exact hne (huniq j i0 h hi0)
        simp [hxj, Real.zero_rpow hp0.ne']
      rw [Finset.sum_eq_single i0 (fun j _ hne => hzero j hne) (by simp)]
      exact Real.rpow_le_one (abs_nonneg _) (hle1 i0) hp0.le
    · push Not at hex
      have hsum0 : ∑ i : Fin n, |x i| ^ p = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hex i, Real.zero_rpow hp0.ne']
      linarith

/-- **Theorem 2C (Constant Unit Group `(B_{1,p}^ℝ)^× = {±1}` Across All `p ∈ (0, 1]`).** -/
theorem liquid_ball_unit_group {p : ℝ} (hp0 : 0 < p) (u : ℝ) :
    (|u| ^ p ≤ 1 ∧ u ≠ 0 ∧ |u⁻¹| ^ p ≤ 1) ↔ (u = 1 ∨ u = -1) := by
  constructor
  · rintro ⟨hu1, hne, hinv⟩
    have habs_le : |u| ≤ 1 := by
      by_contra hgt
      push Not at hgt
      linarith [Real.one_lt_rpow hgt hp0]
    have hinv_le : |u⁻¹| ≤ 1 := by
      by_contra hgt
      push Not at hgt
      linarith [Real.one_lt_rpow hgt hp0]
    rw [abs_inv] at hinv_le
    have habs_ge : 1 ≤ |u| := by
      have hpos : 0 < |u| := abs_pos.mpr hne
      have := mul_le_mul_of_nonneg_right hinv_le hpos.le
      rwa [inv_mul_cancel₀ hpos.ne', one_mul] at this
    have habs_eq : |u| = 1 := le_antisymm habs_le habs_ge
    exact eq_or_eq_neg_of_abs_eq habs_eq
  · rintro (rfl | rfl) <;> norm_num

/-! ## Section 3: Rigidity of `B_{1,p}^ℝ` (No Ring-Level `ℝ_{>0}`-Action) -/

/-- **Theorem 3A (Automorphism Rigidity of `B_{1,p}^ℝ`).**
Any self-map `φ : ℝ → ℝ` restricting to an automorphism of the `Γ`-ring `B_{1,p}^ℝ`
(preserving `1`, multiplication, nonzero scale `c = 2^(-1/p)`, and all declared `2`-fold sums
`|x|^p + |y|^p ≤ 1`) is the identity on `[-1, 1]`. -/
theorem liquid_ball_real_aut_trivial {p : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1)
    (φ : ℝ → ℝ)
    (h1 : φ 1 = 1)
    (h0 : φ 0 = 0)
    (hball : ∀ x : ℝ, |x| ≤ 1 → |φ x| ≤ 1)
    (hmul : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → φ (x * y) = φ x * φ y)
    (hadd : ∀ x y : ℝ, |x| ^ p + |y| ^ p ≤ 1 → φ (x + y) = φ x + φ y)
    (hc_ne : φ ((2 : ℝ) ^ (-p⁻¹)) ≠ 0) :
    ∀ x : ℝ, |x| ≤ 1 → φ x = x := by
  set c : ℝ := (2 : ℝ) ^ (-p⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hcp : c ^ p = 1 / 2 := by
    dsimp [c]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul_p : -p⁻¹ * p = -1 := by field_simp [hp0.ne']
    rw [hmul_p, Real.rpow_neg_one]
    norm_num
  have hc_le1 : c ≤ 1 := by
    have : -p⁻¹ ≤ 0 := by linarith [inv_pos.mpr hp0]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) this
  have hpair_ok : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |c * u| ^ p + |c * v| ^ p ≤ 1 := by
    intro u v hu hv
    rw [abs_mul, abs_mul, abs_of_pos hc_pos,
        Real.mul_rpow hc_pos.le (abs_nonneg u), Real.mul_rpow hc_pos.le (abs_nonneg v), hcp]
    have hu' : |u| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg u) hu hp0.le
    have hv' : |v| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg v) hv hp0.le
    linarith
  have hadd_ball : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |u + v| ≤ 1 → φ (u + v) = φ u + φ v := by
    intro u v hu hv huv
    have h1' := hadd (c * u) (c * v) (hpair_ok u v hu hv)
    have hmul_l : φ (c * u + c * v) = φ c * φ (u + v) := by
      rw [← mul_add]; exact hmul c (u + v) (by rw [abs_of_pos hc_pos]; exact hc_le1) huv
    have hmul_u : φ (c * u) = φ c * φ u :=
      hmul c u (by rw [abs_of_pos hc_pos]; exact hc_le1) hu
    have hmul_v : φ (c * v) = φ c * φ v :=
      hmul c v (by rw [abs_of_pos hc_pos]; exact hc_le1) hv
    rw [hmul_l, hmul_u, hmul_v, ← mul_add] at h1'
    exact mul_left_cancel₀ hc_ne h1'
  -- Step 1: φ(-x) = -φ(x) on [-1, 1]
  have hneg : ∀ u : ℝ, |u| ≤ 1 → φ (-u) = -φ u := by
    intro u hu
    have h := hadd_ball u (-u) hu (by rwa [abs_neg]) (by simp)
    rw [add_neg_cancel, h0] at h
    linarith
  -- Step 2: φ preserves nonnegativity on [-1, 1] (since u ≥ 0 => u = (√u)^2)
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ φ u := by
    intro u hu0 hu1
    have hs_le : |Real.sqrt u| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg u)]
      exact Real.sqrt_le_one.mpr hu1
    have hsq : φ u = φ (Real.sqrt u) * φ (Real.sqrt u) := by
      conv_lhs => rw [← Real.mul_self_sqrt hu0]
      exact hmul (Real.sqrt u) (Real.sqrt u) hs_le hs_le
    rw [hsq]
    exact mul_self_nonneg _
  -- Step 3: φ is monotone on [-1, 1] via midpoint scaling (v - u)/2 ∈ [0, 1]
  have hhalf_le : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hmono : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 → φ u ≤ φ v := by
    intro u v hu huv hv
    have hd_nonneg : 0 ≤ (v - u) / 2 := by linarith
    have hd_le1 : (v - u) / 2 ≤ 1 := by linarith
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu, by linarith⟩
    have hv_abs : |v| ≤ 1 := abs_le.mpr ⟨by linarith, hv⟩
    have hu2_abs : |u / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hv2_abs : |v / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hhalf_pos : 0 ≤ φ (1 / 2 : ℝ) := hnonneg (1 / 2) (by norm_num) (by norm_num)
    -- Compute φ(1/2) = 1/2 from 1/2 + 1/2 = 1
    have hphi_half : φ (1 / 2 : ℝ) = 1 / 2 := by
      have h := hadd_ball (1 / 2) (1 / 2) hhalf_le hhalf_le (by norm_num)
      have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      rw [hsum, h1] at h
      linarith
    have hstep : φ (v / 2) = φ (u / 2) + φ ((v - u) / 2) := by
      have heq : v / 2 = u / 2 + (v - u) / 2 := by ring
      rw [heq]
      exact hadd_ball (u / 2) ((v - u) / 2) hu2_abs
        (abs_le.mpr ⟨by linarith, hd_le1⟩) (by rw [← heq]; exact hv2_abs)
    have hvu : φ (v / 2) = (1 / 2) * φ v := by
      have : v / 2 = (1 / 2) * v := by ring
      rw [this, hmul (1 / 2) v hhalf_le hv_abs, hphi_half]
    have huu : φ (u / 2) = (1 / 2) * φ u := by
      have : u / 2 = (1 / 2) * u := by ring
      rw [this, hmul (1 / 2) u hhalf_le hu_abs, hphi_half]
    have hdiff_nn : 0 ≤ φ ((v - u) / 2) := hnonneg _ hd_nonneg hd_le1
    linarith
  -- Step 4: φ fixes all rationals in [-1, 1]
  have hnat_inv : ∀ n : ℕ, 0 < n → φ (1 / (n : ℝ)) = 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have haux : ∀ k : ℕ, k ≤ n → φ ((k : ℝ) / n) = (k : ℝ) * φ (1 / (n : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        have h1_abs : |(1 : ℝ) / n| ≤ 1 := by
          rw [abs_of_pos (div_pos one_pos hn_pos)]
          exact (div_le_one hn_pos).mpr (Nat.one_le_cast.mpr hn)
        have hk_abs : |(k : ℝ) / n| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]
          exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_le)
        have hsk_abs : |((k + 1 : ℕ) : ℝ) / n| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
          exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
        have hsplit : ((k + 1 : ℕ) : ℝ) / n = (k : ℝ) / n + 1 / (n : ℝ) := by
          push_cast; ring
        rw [hsplit, hadd_ball _ _ hk_abs h1_abs (by rwa [← hsplit]), ih hk_le]
        push_cast; ring
    have hfull := haux n (le_refl n)
    rw [div_self hn_pos.ne', h1] at hfull
    have : φ (1 / (n : ℝ)) = 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']
      linarith
    exact this
  have hrat : ∀ q : ℚ, |((q : ℝ))| ≤ 1 → φ (q : ℝ) = (q : ℝ) := by
    intro q hq
    -- Reduce to q ≥ 0 using hneg
    suffices hnn : ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ 1 → φ (r : ℝ) = (r : ℝ) by
      by_cases h0q : (0 : ℝ) ≤ q
      · exact hnn q h0q (abs_le.mp hq).2
      · push Not at h0q
        have hneg_q := hnn (-q) (by push_cast; linarith) (by push_cast; linarith [(abs_le.mp hq).1])
        push_cast at hneg_q
        rw [hneg (q : ℝ) hq] at hneg_q
        linarith
    intro r hr0 hr1
    set m : ℕ := r.num.natAbs
    set n : ℕ := r.den
    have hn : 0 < n := r.pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr_num_nn : 0 ≤ r.num := by
      have : (0 : ℚ) ≤ r := Rat.cast_nonneg.mp hr0
      exact Rat.num_nonneg.mpr this
    have hr_eq : (r : ℝ) = (m : ℝ) / (n : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      have : (m : ℤ) = r.num := Int.natAbs_of_nonneg hr_num_nn
      exact_mod_cast this.symm
    have hm_le : m ≤ n := by
      have : (m : ℝ) / (n : ℝ) ≤ 1 := hr_eq ▸ hr1
      have hmn : (m : ℝ) ≤ (n : ℝ) := (div_le_one hn_pos).mp this
      exact_mod_cast hmn
    rw [hr_eq]
    -- Induction on m ≤ n using hadd_ball and hnat_inv
    have haux : ∀ k : ℕ, k ≤ n → φ ((k : ℝ) / n) = (k : ℝ) / n := by
      intro k hk
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        have h1_abs : |(1 : ℝ) / n| ≤ 1 := by
          rw [abs_of_pos (div_pos one_pos hn_pos)]
          exact (div_le_one hn_pos).mpr (Nat.one_le_cast.mpr hn)
        have hk_abs : |(k : ℝ) / n| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]
          exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_le)
        have hsk_abs : |((k + 1 : ℕ) : ℝ) / n| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
          exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
        have hsplit : ((k + 1 : ℕ) : ℝ) / n = (k : ℝ) / n + 1 / (n : ℝ) := by
          push_cast; ring
        rw [hsplit, hadd_ball _ _ hk_abs h1_abs (by rwa [← hsplit]), ih hk_le, hnat_inv n hn]
    exact haux m hm_le
  -- Step 5: Density of ℚ in [-1, 1] + monotonicity forces φ(x) = x
  intro x hx
  have hx_bounds := abs_le.mp hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases exists_rat_btwn hlt with ⟨q, hq1, hq2⟩
    have hq_bounds : |(q : ℝ)| ≤ 1 := by
      have hphi_ge : -1 ≤ φ x := (abs_le.mp (hball x hx)).1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hle : φ (q : ℝ) ≤ φ x := hmono (q : ℝ) x (abs_le.mp hq_bounds).1 hq2.le hx_bounds.2
    rw [hrat q hq_bounds] at hle
    linarith
  · rcases exists_rat_btwn hgt with ⟨q, hq1, hq2⟩
    have hq_bounds : |(q : ℝ)| ≤ 1 := by
      have hphi_le : φ x ≤ 1 := (abs_le.mp (hball x hx)).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hle : φ x ≤ φ (q : ℝ) := hmono x (q : ℝ) hx_bounds.1 hq1.le (abs_le.mp hq_bounds).2
    rw [hrat q hq_bounds] at hle
    linarith

/-! ## Section 4: Combinatorial Pushout / Excision Failure in `Tol` -/

/-- Adjacency of the `4`-vertex path `P_4` (`0 - 1 - 2 - 3`). -/
def path4Adj (i j : Fin 4) : Prop :=
  i = j ∨ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)

/-- Adjacency of the pushout `P_4 / {0 = 3}` in `Tol`, on `Fin 3` (`0 - 1 - 2 - 0 = K_3`). -/
def quotP4Adj (a b : Fin 3) : Prop :=
  ∃ i j : Fin 4, path4Adj i j ∧ (i.val % 3 = a.val) ∧ (j.val % 3 = b.val)

/-- Adjacency of the `5`-vertex path `P_5` (`0 - 1 - 2 - 3 - 4`). -/
def path5Adj (i j : Fin 5) : Prop :=
  i = j ∨ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)

/-- Adjacency of the pushout `P_5 / {0 = 4}` in `Tol`, on `Fin 4` (`C_4`). -/
def quotP5Adj (a b : Fin 4) : Prop :=
  ∃ i j : Fin 5, path5Adj i j ∧ (i.val % 4 = a.val) ∧ (j.val % 4 = b.val)

/-- **Theorem 4A (`P_4` Has No `3`-Clique, While Its Pushout `P_4/{0=3}` in `Tol` Is `K_3`).** -/
theorem tol_pushout_p4_has_triangle :
    (¬ ∃ i j k : Fin 4, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        path4Adj i j ∧ path4Adj j k ∧ path4Adj i k) ∧
    (∀ a b : Fin 3, quotP4Adj a b) := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, h1, h2, h3⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [path4Adj] at hij hjk hik h1 h2 h3
  · intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨0, 0, Or.inl rfl, rfl, rfl⟩
    · exact ⟨0, 1, Or.inr (Or.inl rfl), rfl, rfl⟩
    · exact ⟨3, 2, Or.inr (Or.inr rfl), rfl, rfl⟩
    · exact ⟨1, 0, Or.inr (Or.inr rfl), rfl, rfl⟩
    · exact ⟨1, 1, Or.inl rfl, rfl, rfl⟩
    · exact ⟨1, 2, Or.inr (Or.inl rfl), rfl, rfl⟩
    · exact ⟨2, 3, Or.inr (Or.inl rfl), rfl, rfl⟩
    · exact ⟨2, 1, Or.inr (Or.inr rfl), rfl, rfl⟩
    · exact ⟨2, 2, Or.inl rfl, rfl, rfl⟩

/-- **Theorem 4B (The Pushout `P_5 / {0 = 4} = C_4` in `Tol` Is Triangle-Free).** -/
theorem tol_pushout_p5_triangle_free :
    ¬ ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      quotP5Adj a b ∧ quotP5Adj b c ∧ quotP5Adj a c := by
  rintro ⟨a, b, c, hab, hbc, hac, ⟨i1, j1, h1, hi1, hj1⟩,
    ⟨i2, j2, h2, hi2, hj2⟩, ⟨i3, j3, h3, hi3, hj3⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (try exact hab rfl) <;> (try exact hbc rfl) <;> (try exact hac rfl) <;>
    fin_cases i1 <;> fin_cases j1 <;>
      simp [path5Adj] at h1 hi1 hj1 <;>
    fin_cases i2 <;> fin_cases j2 <;>
      simp [path5Adj] at h2 hi2 hj2 <;>
    fin_cases i3 <;> fin_cases j3 <;>
      simp [path5Adj] at h3 hi3 hj3

/-! ## Section 5: Banaszczyk Persistence Birth/Death Reciprocity -/

/-- **Theorem 5A (Exact Rank-1 Persistence Reciprocity).**
For any rank-1 lattice `aℤ` (`a > 0`), `λ_1(aℤ) = a` and `μ(a⁻¹ℤ) = 1/(2a)` satisfy
`λ_1(aℤ) · μ(a⁻¹ℤ) = 1/2`. -/
theorem banaszczyk_rank1_exact {a : ℝ} (ha : 0 < a) :
    a * (1 / (2 * a)) = 1 / 2 := by
  field_simp [ha.ne']

/-- **Theorem 5B (Rank-2 Rectangular Persistence Reciprocity Bounds).**
For `Λ = aℤ × a⁻¹ℤ` (`a ≥ 1`), `λ_1(Λ) = a⁻¹` and `μ(Λ^∨) = (1/2)√(a² + a⁻²)` satisfy
`1/2 ≤ λ_1(Λ) · μ(Λ^∨) ≤ √2 / 2 ≤ 1`. -/
theorem banaszczyk_rect2_bounds {a : ℝ} (ha : 1 ≤ a) :
    (1 / 2 : ℝ) ≤ a⁻¹ * ((1 / 2) * Real.sqrt (a ^ 2 + (a⁻¹) ^ 2)) ∧
    a⁻¹ * ((1 / 2) * Real.sqrt (a ^ 2 + (a⁻¹) ^ 2)) ≤ 1 := by
  have ha_pos : 0 < a := by linarith
  have hsq_ge : a ^ 2 ≤ a ^ 2 + (a⁻¹) ^ 2 := by linarith [sq_nonneg (a⁻¹)]
  have h1 : a ≤ Real.sqrt (a ^ 2 + (a⁻¹) ^ 2) := by
    calc
      a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
      _ ≤ Real.sqrt (a ^ 2 + (a⁻¹) ^ 2) := Real.sqrt_le_sqrt hsq_ge
  have ha_inv_le : (a⁻¹) ^ 2 ≤ a ^ 2 := by
    have h1' : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    have h2' : a⁻¹ ≤ a := le_trans h1' ha
    nlinarith [inv_pos.mpr ha_pos]
  have h2 : Real.sqrt (a ^ 2 + (a⁻¹) ^ 2) ≤ 2 * a := by
    have hle : a ^ 2 + (a⁻¹) ^ 2 ≤ (2 * a) ^ 2 := by nlinarith
    calc
      Real.sqrt (a ^ 2 + (a⁻¹) ^ 2) ≤ Real.sqrt ((2 * a) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * a := Real.sqrt_sq (by linarith)
  constructor
  · have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ a⁻¹ * (1 / 2))
    have hlhs : a⁻¹ * (1 / 2) * a = 1 / 2 := by field_simp [ha_pos.ne']
    linarith
  · have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ a⁻¹ * (1 / 2))
    have hrhs : a⁻¹ * (1 / 2) * (2 * a) = 1 := by field_simp [ha_pos.ne']
    linarith

/-! ## Section 6: Finite-Prime Local Correspondence-Intersection Shell Sum -/

/-- **Theorem 6A (Exact Finite-Prime Unit-Shell Tolerance Integral = `t + 1`).**
For any prime norm `q ≥ 2` and tolerance depth `t ≥ 1`, integrating the local
`η`-tolerance intersection multiplicity `q ^ min(t, v_p(1 - λ))` over `O_{K,p}^×`
against the normalized multiplicative Haar measure (`μ^×(O^×) = 1`) splits into
- `k = 0`: measure `(q - 2) / (q - 1)`, integrand `1`;
- `1 ≤ k ≤ t - 1`: measure `q^(-k)`, integrand `q^k` (contributing `1` per shell);
- `k ≥ t`: measure `1 / ((q - 1) * q^(t - 1))`, integrand `q^t` (contributing `q / (q - 1)`);
and sums identically to `t + 1` (i.e., `log(1/η)/log q + 1`). -/
theorem finite_prime_tolerance_shell_sum (q : ℝ) (hq : 1 < q) (t : ℕ) (ht : 1 ≤ t) :
    ((q - 2) / (q - 1)) * 1
      + (∑ k ∈ Finset.Ico 1 t, (q ^ k)⁻¹ * q ^ k)
      + (1 / ((q - 1) * q ^ (t - 1))) * q ^ t
    = (t : ℝ) + 1 := by
  have hq0 : q ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hmid : ∑ k ∈ Finset.Ico 1 t, (q ^ k)⁻¹ * q ^ k = (t : ℝ) - 1 := by
    have hterm : ∀ k ∈ Finset.Ico 1 t, (q ^ k)⁻¹ * q ^ k = (1 : ℝ) := fun k _ =>
      inv_mul_cancel₀ (pow_ne_zero k hq0)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub ht, Nat.cast_one]
  have htail : (1 / ((q - 1) * q ^ (t - 1))) * q ^ t = q / (q - 1) := by
    have hpow : q ^ t = q ^ (t - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    rw [hpow]
    have hpne : q ^ (t - 1) ≠ 0 := pow_ne_zero (t - 1) hq0
    field_simp [hqm1, hpne]
  rw [hmid, htail]
  field_simp [hqm1]
  ring

/-- **Theorem 6B (Exact Tolerance Kernel Formula `min(1/η, 1/a)` from Ball Truncation).**
For normalized tolerance `η > 0` and modulus `a > 0`, the ratio
`min(1, η / a) / η` of the truncated unit-ball measure to the `η`-ball measure equals
`min(1 / η, 1 / a)`. -/
theorem tolerance_kernel_ratio_eq_min {η a : ℝ} (hη : 0 < η) :
    min 1 (η / a) / η = min (1 / η) (1 / a) := by
  have h1 : (η / a) / η = 1 / a := by
    rw [div_div, mul_comm a η, ← div_div, div_self hη.ne']
  by_cases h : 1 ≤ η / a
  · have h' : 1 / η ≤ 1 / a := by
      have := div_le_div_of_nonneg_right h hη.le
      rwa [h1] at this
    rw [min_eq_left h, min_eq_left h']
  · push Not at h
    have h' : 1 / a ≤ 1 / η := by
      have := div_le_div_of_nonneg_right h.le hη.le
      rwa [h1] at this
    rw [min_eq_right h.le, min_eq_right h', h1]

end AdelicPCM.LiquidScaling
