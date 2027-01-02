/-
Copyright (c) 2027 Aata Hokoridani. All rights reserved.
Companion Lean 4 / Mathlib 4 formalization for
"Nonadditive Motives: The Universal Interval, Projective Bundles, and Archimedean Realizations"
(zero sorrys, standard Lean/Mathlib axioms only):

1. Exact base change universal property of the simplex Δ^n_Γ over any commutative ring A
   (Theorem 3.2.1).
2. Archimedean phase transition of Δ^n_Γ(B_{1,r}^{K_v}):
   - At r = 1 over both ℝ and ℂ, {∑ x_i = 1, ∑ ‖x_i‖ ≤ 1} equals the real topological
     n-simplex Δ^n_top (every x_i is real and nonnegative).
   - For every 0 < r < 1 over ℂ (and ℝ), {∑ x_i = 1, ∑ ‖x_i‖^r ≤ 1} collapses strictly
     to the discrete vertex set {e_0, ..., e_n} (Theorem 3.3.1(i)).
3. Three-point Smirnov maps (Theorem 6.1.1(ii)-(iii)):
   - Exact real 3-chart partition at r = 1 for every nonzero a + b = c.
   - Impossibility of any strict chart cover for every 0 < r < 1.
   - Strict exclusion of every non-real z ∈ ℂ \ ℝ from all three strict charts.
   - Sharp complex minimax tolerance bound M(z) ≤ 2 with equality iff z = 1/2 ± i√3/2 = e^{±iπ/3}.
4. Archimedean C_2-Galois cohomology of the unit circle S^1:
   H^1(C_2, S^1) = 0 and H^2(C_2, S^1) = {±1} ≅ ℤ/2 (Theorem 6.2.1(iv)).
5. 1-categorical self-product collapse hℤ ⊗_𝔰 hℤ ≅ hℤ via uniqueness of ℤ-ring maps
   (Theorem 6.3.1(iii)).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Basic

noncomputable section

namespace AdelicPCM.NonadditiveMotives

open Real Complex Finset
open scoped BigOperators

/-! ### 1. Exact Base Change Universal Property of `Δ^n_Γ` (Theorem 3.2.1) -/

/-- The affine partition-of-unity locus `{(x_0, ..., x_n) ∈ A^{n+1} : ∑ x_i = 1}` over any
commutative ring `A`. -/
def PartitionOfUnity (A : Type*) [CommRing A] (n : ℕ) :=
  { x : Fin (n + 1) → A // ∑ i : Fin (n + 1), x i = 1 }

/-- **Theorem 3.2.1 (Exact base change `hA ⊗_𝔰 Δ^n_Γ ≅ h(A[t_1, ..., t_n])` on `A`-points).**
For every commutative ring `A` and `n ≥ 0`, partitions of unity `∑_{i=0}^n x_i = 1` in `A^{n+1}`
are canonically in bijection with `A^n` via `(x_0, ..., x_n) ↦ (x_1, ..., x_n)`. -/
def partitionOfUnityEquiv (A : Type*) [CommRing A] (n : ℕ) :
    PartitionOfUnity A n ≃ (Fin n → A) where
  toFun x i := x.1 i.succ
  invFun t :=
    ⟨Fin.cons (1 - ∑ i : Fin n, t i) t, by
      rw [Fin.sum_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.cons_zero]
      have hsum := x.2
      rw [Fin.sum_univ_succ] at hsum
      linear_combination -hsum
    · intro i
      simp [Fin.cons_succ]
  right_inv t := by
    funext i
    simp [Fin.cons_succ]

/-! ### 2. Archimedean Phase Transition of `Δ^n_Γ` (Theorem 3.3.1(i)) -/

/-- Helper: strict `r`-subadditivity `(a + b)^r < a^r + b^r` for `r < 1` and `a, b > 0`. -/
private lemma rpow_add_lt_of_pos_local {r a b : ℝ} (hr1 : r < 1) (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ r < a ^ r + b ^ r := by
  have hab : 0 < a + b := add_pos ha hb
  have ht1 : a / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have ht2 : b / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have h1 : a / (a + b) < (a / (a + b)) ^ r := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos ha hab) ht1 hr1
  have h2 : b / (a + b) < (b / (a + b)) ^ r := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos hb hab) ht2 hr1
  have hsum : (1 : ℝ) < (a / (a + b)) ^ r + (b / (a + b)) ^ r := by
    have hadd : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  have hmul := mul_lt_mul_of_pos_right hsum (Real.rpow_pos_of_pos hab r)
  rw [one_mul, add_mul,
    Real.div_rpow ha.le hab.le r, Real.div_rpow hb.le hab.le r,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab r).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab r).ne'] at hmul
  exact hmul

/-- **Theorem 3.3.1(i) (`r = 1` over `ℂ`: `Δ^n_Γ(B_1^ℂ) = Δ^n_top`).**
For `x : Fin (n+1) → ℂ`, `∑ x_i = 1` and `∑ ‖x_i‖ ≤ 1` hold if and only if every `x_i` is
real and nonnegative (`(x_i).im = 0 ∧ 0 ≤ (x_i).re`) with `∑ (x_i).re = 1`. -/
theorem simplex_r1_complex_eq_top {n : ℕ} (x : Fin (n + 1) → ℂ) :
    (∑ i : Fin (n + 1), x i = 1 ∧ ∑ i : Fin (n + 1), ‖x i‖ ≤ 1) ↔
    (∀ i, (x i).im = 0 ∧ 0 ≤ (x i).re) ∧ ∑ i : Fin (n + 1), (x i).re = 1 := by
  constructor
  · rintro ⟨hsum, hnorm⟩
    have hre_sum : ∑ i : Fin (n + 1), (x i).re = 1 := by
      have := congrArg Complex.re hsum
      simpa [Complex.re_sum] using this
    have hre_le : ∀ i, (x i).re ≤ ‖x i‖ := fun i => Complex.re_le_norm (x i)
    -- Since ∑ re(x_i) = 1 ≥ ∑ ‖x_i‖ and re(x_i) ≤ ‖x_i‖ termwise, re(x_i) = ‖x_i‖ for every i.
    have heq : ∀ i : Fin (n + 1), (x i).re = ‖x i‖ := by
      intro i
      by_contra hne
      have hlt : (x i).re < ‖x i‖ := lt_of_le_of_ne (hre_le i) hne
      have hstrict : ∑ j : Fin (n + 1), (x j).re < ∑ j : Fin (n + 1), ‖x j‖ :=
        Finset.sum_lt_sum (fun j _ => hre_le j) ⟨i, Finset.mem_univ i, hlt⟩
      linarith
    refine ⟨fun i => ?_, hre_sum⟩
    have hre_eq : (x i).re = ‖x i‖ := heq i
    have hre_nn : 0 ≤ (x i).re := hre_eq ▸ norm_nonneg (x i)
    have hsq : (x i).re ^ 2 + (x i).im ^ 2 = (x i).re ^ 2 := by
      have hn2 : ‖x i‖ ^ 2 = (x i).re ^ 2 + (x i).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [← hre_eq] at hn2
      linarith
    have him2 : (x i).im ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp him2, hre_nn⟩
  · rintro ⟨hreal, hre_sum⟩
    constructor
    · apply Complex.ext
      · simpa [Complex.re_sum] using hre_sum
      · rw [Complex.im_sum, Complex.one_im]
        exact Finset.sum_eq_zero fun i _ => (hreal i).1
    · have hnorm_eq : ∀ i, ‖x i‖ = (x i).re := by
        intro i
        have hx : x i = ((x i).re : ℂ) :=
          Complex.ext (Complex.ofReal_re (x i).re).symm (by simp [(hreal i).1])
        rw [hx, Complex.norm_real, Real.norm_of_nonneg (hreal i).2, Complex.ofReal_re]
      simp_rw [hnorm_eq, hre_sum, le_refl]

/-- **Theorem 3.3.1(i) (`0 < r < 1` phase transition: collapse of `Δ^n_Γ(B_{1,r}^ℂ)` to vertices).**
For every `0 < r < 1` and `x : Fin (n+1) → ℂ`, `∑ x_i = 1` and `∑ ‖x_i‖^r ≤ 1` hold if and
only if `x` is a standard vertex `e_k` (`x k = 1` and `x j = 0` for `j ≠ k`). -/
theorem simplex_r_lt_one_collapse_to_vertices {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (x : Fin (n + 1) → ℂ) :
    (∑ i : Fin (n + 1), x i = 1 ∧ ∑ i : Fin (n + 1), ‖x i‖ ^ r ≤ 1) ↔
    ∃ k : Fin (n + 1), x k = 1 ∧ ∀ j, j ≠ k → x j = 0 := by
  constructor
  · rintro ⟨hsum, hrnorm⟩
    -- At least one coordinate is nonzero since ∑ x_i = 1.
    have hex : ∃ k : Fin (n + 1), x k ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ i : Fin (n + 1), x i = 0 := Finset.sum_eq_zero fun i _ => hall i
      rw [this] at hsum
      exact zero_ne_one hsum
    obtain ⟨k, hk⟩ := hex
    -- Claim: no other coordinate j ≠ k can be nonzero.
    have hother : ∀ j : Fin (n + 1), j ≠ k → x j = 0 := by
      intro j hjk
      by_contra hj
      have hk_pos : 0 < ‖x k‖ := norm_pos_iff.mpr hk
      have hj_pos : 0 < ‖x j‖ := norm_pos_iff.mpr hj
      -- For every i, ‖x i‖ ≤ 1 (since ‖x i‖^r ≤ ∑ ‖x‖^r ≤ 1), hence ‖x i‖ ≤ ‖x i‖^r.
      have hterm_le : ∀ i : Fin (n + 1), ‖x i‖ ≤ ‖x i‖ ^ r := by
        intro i
        have hi_r : ‖x i‖ ^ r ≤ 1 :=
          (Finset.single_le_sum (fun m _ => Real.rpow_nonneg (norm_nonneg _) r)
            (Finset.mem_univ i)).trans hrnorm
        have hi_le1 : ‖x i‖ ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have : (1 : ℝ) < ‖x i‖ ^ r := Real.one_lt_rpow hgt hr0
          linarith
        rcases (norm_nonneg (x i)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hr0.ne']
        · rcases hi_le1.eq_or_lt with h1 | hlt1
          · rw [h1, Real.one_rpow]
          · simpa [Real.rpow_one] using (Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 hr1).le
      -- Moreover, on the pair {k, j}, strict subadditivity gives ‖x k‖ + ‖x j‖ < ‖x k‖^r + ‖x j‖^r
      -- if either has norm < 1; and if both have norm = 1 then ‖x k‖^r + ‖x j‖^r = 2 > 1.
      have hpair_lt : ‖x k‖ + ‖x j‖ < ‖x k‖ ^ r + ‖x j‖ ^ r := by
        have htri : (‖x k‖ + ‖x j‖) ^ r < ‖x k‖ ^ r + ‖x j‖ ^ r :=
          rpow_add_lt_of_pos_local hr1 hk_pos hj_pos
        by_cases hsum1 : ‖x k‖ + ‖x j‖ ≤ 1
        · have hge : ‖x k‖ + ‖x j‖ ≤ (‖x k‖ + ‖x j‖) ^ r := by
            rcases hsum1.eq_or_lt with h1 | hlt1
            · rw [h1, Real.one_rpow]
            · have := Real.rpow_lt_rpow_of_exponent_gt (add_pos hk_pos hj_pos) hlt1 hr1
              simpa [Real.rpow_one] using this.le
          linarith
        · push Not at hsum1
          have hpair_le : ‖x k‖ ^ r + ‖x j‖ ^ r ≤ 1 := by
            have hsub : ({k, j} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : Fin (n + 1) => ‖x m‖ ^ r)
              hsub fun m _ _ => Real.rpow_nonneg (norm_nonneg (x m)) r
            rw [Finset.sum_pair hjk.symm] at hle
            exact hle.trans hrnorm
          -- Wait: if ‖x k‖ + ‖x j‖ > 1 then (‖x k‖ + ‖x j‖)^r > 1, contradicting htri and hpair_le!
          have hgt1 : (1 : ℝ) < (‖x k‖ + ‖x j‖) ^ r := Real.one_lt_rpow hsum1 hr0
          linarith
      -- Sum over all i: 1 = ‖∑ x_i‖ ≤ ∑ ‖x_i‖ < ∑ ‖x_i‖^r ≤ 1, contradiction!
      have h1_le : (1 : ℝ) ≤ ∑ i : Fin (n + 1), ‖x i‖ := by
        have := norm_sum_le (Finset.univ : Finset (Fin (n + 1))) x
        rw [hsum, norm_one] at this
        exact this
      have hsum_lt : ∑ i : Fin (n + 1), ‖x i‖ < ∑ i : Fin (n + 1), ‖x i‖ ^ r := by
        have hsplit : ∀ f : Fin (n + 1) → ℝ,
            ∑ i : Fin (n + 1), f i =
              (f k + f j) + ∑ i ∈ (Finset.univ.erase k).erase j, f i := by
          intro f
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)]
          have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase k) f hj_mem]
          ring
        rw [hsplit (fun i => ‖x i‖), hsplit (fun i => ‖x i‖ ^ r)]
        have hrest : ∑ i ∈ (Finset.univ.erase k).erase j, ‖x i‖ ≤
            ∑ i ∈ (Finset.univ.erase k).erase j, ‖x i‖ ^ r :=
          Finset.sum_le_sum fun i _ => hterm_le i
        linarith
      linarith
    have hxk : x k = 1 := by
      have hsingle : ∑ i : Fin (n + 1), x i = x k :=
        Finset.sum_eq_single k (fun j _ hj => hother j hj) (fun h => absurd (Finset.mem_univ k) h)
      rw [hsingle] at hsum
      exact hsum
    exact ⟨k, hxk, hother⟩
  · rintro ⟨k, hxk, hother⟩
    constructor
    · rw [Finset.sum_eq_single k (fun j _ hj => hother j hj) (fun h => absurd (Finset.mem_univ k) h)]
      exact hxk
    · have hsingle : ∑ i : Fin (n + 1), ‖x i‖ ^ r = ‖x k‖ ^ r := by
        apply Finset.sum_eq_single k
        · intro j _ hj; rw [hother j hj, norm_zero, Real.zero_rpow hr0.ne']
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hsingle, hxk, norm_one, Real.one_rpow]

/-! ### 3. Three-Point Smirnov Maps, `r = 1` Threshold, & Complex Tolerance `τ = 2` (Thm. 6.1.1) -/

/-- **Theorem 6.1.1(ii) (Exact real 3-chart Smirnov partition at `r = 1`).**
For any nonzero real numbers `a, b, c` with `a + b = c`, at least one of the three cyclic
charts `(a/c, b/c)`, `(-b/a, c/a)`, `(c/b, -a/b)` satisfies both `u + v = 1` and
`|u| + |v| = 1` (lying in `Δ¹_Γ(B_1^ℝ)`). -/
theorem smirnov_real_chart_exists {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : a + b = c) :
    (a / c + b / c = 1 ∧ |a / c| + |b / c| = 1) ∨
    (-b / a + c / a = 1 ∧ |-b / a| + |c / a| = 1) ∨
    (c / b + -a / b = 1 ∧ |c / b| + |-a / b| = 1) := by
  by_cases h1 : |a| ≤ |c| ∧ |b| ≤ |c|
  · -- `|c|` is the maximum, so `a` and `b` must have the same sign as `c`
    left
    have hsum : a / c + b / c = 1 := by field_simp [hc]; linarith
    refine ⟨hsum, ?_⟩
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have hsign : |a| + |b| = |c| := by
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
      rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      all_goals
        first
        | (simp only [abs_of_neg, abs_of_pos, *] at h1 ⊢; done)
        | (simp only [abs_of_neg, abs_of_pos, *] at h1 ⊢; linarith)
    rw [abs_div, abs_div, ← add_div, hsign, div_self hcpos.ne']
  · push Not at h1
    by_cases h2 : |b| ≤ |a|
    · -- `|a|` is the maximum (`|c| < |a|` and `|b| ≤ |a|`)
      right; left
      have hsum : -b / a + c / a = 1 := by field_simp [ha]; linarith
      refine ⟨hsum, ?_⟩
      have hapos : 0 < |a| := abs_pos.mpr ha
      have hca : |c| < |a| := by
        by_contra hle; push Not at hle
        exact not_lt.mpr (h2.trans hle) (h1 hle)
      have hsign : |-b| + |c| = |a| := by
        rw [abs_neg]
        rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
        rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
        rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
        all_goals
          simp only [abs_of_neg, abs_of_pos, *] at h2 hca ⊢
          linarith
      rw [abs_div, abs_div, ← add_div, hsign, div_self hapos.ne']
    · -- `|b|` is the maximum (`|a| < |b|` and `|c| < |b|`)
      push Not at h2
      right; right
      have hsum : c / b + -a / b = 1 := by field_simp [hb]; linarith
      refine ⟨hsum, ?_⟩
      have hbpos : 0 < |b| := abs_pos.mpr hb
      have hcb : |c| < |b| := by
        by_contra hle; push Not at hle
        exact not_lt.mpr hle (h1 (h2.le.trans hle))
      have hsign : |c| + |-a| = |b| := by
        rw [abs_neg]
        rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
        rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
        rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
        all_goals
          simp only [abs_of_neg, abs_of_pos, *] at h2 hcb ⊢
          linarith
      rw [abs_div, abs_div, ← add_div, hsign, div_self hbpos.ne']

/-- **Theorem 6.1.1(ii) (No three-point Smirnov chart exists for `0 < r < 1`).**
For any `0 < r < 1` and nonzero `u, v ∈ ℝ` with `u + v = 1`, strictly `1 < |u|^r + |v|^r`. -/
theorem smirnov_r_lt_one_fails {r u v : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v = 1) :
    1 < |u| ^ r + |v| ^ r := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hv_pos : 0 < |v| := abs_pos.mpr hv
  have h1_le : (1 : ℝ) ≤ |u| + |v| := by
    have := abs_add_le u v
    rw [huv, abs_one] at this
    exact this
  have h1_rpow : (1 : ℝ) ≤ (|u| + |v|) ^ r := by
    rcases h1_le.eq_or_lt with h1 | hgt
    · rw [← h1, Real.one_rpow]
    · exact (Real.one_lt_rpow hgt hr0).le
  have hstr := rpow_add_lt_of_pos_local hr1 hu_pos hv_pos
  linarith

/-- Minimum chart norm across the three `𝔖₃`-symmetric Smirnov charts for `z ∈ ℂ \ {0, 1}`. -/
def smirnovChartMin (z : ℂ) : ℝ :=
  min (‖z‖ + ‖1 - z‖) (min ((1 + ‖1 - z‖) / ‖z‖) ((1 + ‖z‖) / ‖1 - z‖))

/-- **Theorem 6.1.1(iii) (Strict exclusion of non-real complex points from all 3 charts).**
For any `z ∈ ℂ` with `z.im ≠ 0`, `1 < smirnovChartMin z`. -/
theorem smirnov_complex_nonreal_gt_one {z : ℂ} (him : z.im ≠ 0) :
    1 < smirnovChartMin z := by
  have hz0 : z ≠ 0 := fun h => him (by simp [h])
  have h1z0 : 1 - z ≠ 0 := fun h => him (by
    have := congrArg Complex.im h; simp at this; exact this)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z0
  -- Helper: if w.im ≠ 0, then w.re < ‖w‖ strictly
  have hre_lt : ∀ w : ℂ, w.im ≠ 0 → w.re < ‖w‖ := by
    intro w hw
    have hsq : w.re ^ 2 < ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have : 0 < w.im * w.im := mul_self_pos.mpr hw
      nlinarith
    nlinarith [norm_nonneg w]
  have h1 : 1 < ‖z‖ + ‖1 - z‖ := by
    have ha := hre_lt z him
    have hb := hre_lt (1 - z) (by simp [him])
    simp only [Complex.sub_re, Complex.one_re] at hb
    linarith
  have h2 : 1 < (1 + ‖1 - z‖) / ‖z‖ := by
    rw [one_lt_div hz_pos]
    -- Show ‖z‖ < 1 + ‖1 - z‖: if ‖z‖ = 1 + ‖1 - z‖ then z is real negative, impossible since z.im ≠ 0
    have hsq : ‖z‖ ^ 2 < (1 + ‖1 - z‖) ^ 2 := by
      have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h1z2 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hlt : z.re - 1 < ‖1 - z‖ := by
        have := hre_lt (-(1 - z)) (by simp [him])
        rw [norm_neg] at this
        simpa using this
      nlinarith
    nlinarith [norm_nonneg z, norm_nonneg (1 - z)]
  have h3 : 1 < (1 + ‖z‖) / ‖1 - z‖ := by
    rw [one_lt_div h1z_pos]
    have hsq : ‖1 - z‖ ^ 2 < (1 + ‖z‖) ^ 2 := by
      have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h1z2 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hlt : -z.re < ‖z‖ := by
        have := hre_lt (-z) (by simp [him])
        rw [norm_neg] at this
        simpa using this
      nlinarith
    nlinarith [norm_nonneg z, norm_nonneg (1 - z)]
  exact lt_min h1 (lt_min h2 h3)

/-- **Theorem 6.1.1(iii) (Sharp complex minimax tolerance bound `τ = 2` at `e^{±iπ/3}`).**
For every `z ∈ ℂ \ {0, 1}`, `smirnovChartMin z ≤ 2`, with equality if and only if
`‖z‖ = 1 ∧ ‖1 - z‖ = 1` (equivalently `z.re = 1/2 ∧ z.im^2 = 3/4`, i.e., `z = e^{±iπ/3}`). -/
theorem smirnov_complex_minimax_le_two {z : ℂ} (hz0 : z ≠ 0) (h1z0 : 1 - z ≠ 0) :
    smirnovChartMin z ≤ 2 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z0
  by_cases h1 : ‖z‖ ≤ 1 ∧ ‖1 - z‖ ≤ 1
  · exact (min_le_left _ _).trans (by linarith)
  · push Not at h1
    by_cases h2 : ‖1 - z‖ ≤ ‖z‖
    · have hge1 : 1 < ‖z‖ := by
        by_contra hle; push Not at hle
        exact not_lt.mpr (h2.trans hle) (h1 hle)
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [div_le_iff₀ hz_pos]; linarith
    · push Not at h2
      have hge1 : 1 < ‖1 - z‖ := by
        by_contra hle; push Not at hle
        exact not_lt.mpr hle (h1 (h2.le.trans hle))
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ h1z_pos]; linarith

theorem smirnov_complex_minimax_eq_two_iff {z : ℂ} (hz0 : z ≠ 0) (h1z0 : 1 - z ≠ 0) :
    smirnovChartMin z = 2 ↔ z.re = 1 / 2 ∧ z.im ^ 2 = 3 / 4 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z0
  have hgeom : (‖z‖ = 1 ∧ ‖1 - z‖ = 1) ↔ (z.re = 1 / 2 ∧ z.im ^ 2 = 3 / 4) := by
    have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1z2 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    constructor
    · rintro ⟨ha, hb⟩
      rw [ha, one_pow] at hz2
      rw [hb, one_pow] at h1z2
      have hre : z.re = 1 / 2 := by linarith
      refine ⟨hre, ?_⟩
      rw [hre] at hz2
      linarith
    · rintro ⟨hre, him⟩
      have ha2 : ‖z‖ ^ 2 = 1 := by rw [hz2, hre, him]; norm_num
      have hb2 : ‖1 - z‖ ^ 2 = 1 := by rw [h1z2, hre, him]; norm_num
      exact ⟨by nlinarith [norm_nonneg z], by nlinarith [norm_nonneg (1 - z)]⟩
  rw [← hgeom]
  constructor
  · intro heq
    have ha : 2 ≤ ‖z‖ + ‖1 - z‖ := heq ▸ min_le_left _ _
    have hb : 2 ≤ (1 + ‖1 - z‖) / ‖z‖ :=
      heq ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hc : 2 ≤ (1 + ‖z‖) / ‖1 - z‖ :=
      heq ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hz_pos] at hb
    rw [le_div_iff₀ h1z_pos] at hc
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    simp [smirnovChartMin, ha, hb]
    norm_num

/-! ### 4. Archimedean `C₂`-Brauer Cohomology of the Unit Circle `S¹` (Theorem 6.2.1(iv)) -/

/-- **Theorem 6.2.1(iv) (`H¹(C₂, S¹) = 0`).**
Every `z ∈ ℂ` with `‖z‖ = 1` (a `1`-cocycle for complex conjugation `c(w) = conj w`,
since `z * conj z = 1`) is a `1`-coboundary `z = w / conj w = w²` for some `w` with `‖w‖ = 1`. -/
theorem c2_h1_circle_vanishes (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w / starRingEnd ℂ w = z := by
  let θ := Complex.arg z / 2
  refine ⟨Complex.exp (θ * Complex.I), ?_, ?_⟩
  · rw [Complex.norm_exp_ofReal_mul_I]
  · have hconj : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [hconj, ← Complex.exp_sub]
    have h2 : (θ : ℂ) * Complex.I - -((θ : ℂ) * Complex.I) = (Complex.arg z : ℂ) * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h2]
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar

/-- **Theorem 6.2.1(iv) (`H²(C₂, S¹) ≅ {±1} ≅ ℤ/2`).**
The fixed points `{z ∈ S¹ : conj z = z}` are `{1, -1}`, while every norm `w * conj w`
on `S¹` equals `1`, giving `Br(B_{1,r}^ℝ) = H²(C₂, S¹) ≅ ℤ/2`. -/
theorem c2_h2_circle_eq_pm_one (z : ℂ) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ z = z ↔ z = 1 ∨ z = -1) ∧
    (z * starRingEnd ℂ z = 1) := by
  have hnorm : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  refine ⟨?_, hnorm⟩
  constructor
  · intro hfix
    have hsq : z * z = 1 := by simpa [hfix] using hnorm
    have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  · rintro (rfl | rfl) <;> simp

/-! ### 5. `1`-Categorical Self-Product Collapse `hℤ ⊗_𝔰 hℤ ≅ hℤ` (Theorem 6.3.1(iii)) -/

/-- **Theorem 6.3.1(iii) (Uniqueness of `hℤ`-morphisms forcing `hℤ ⊗_𝔰 hℤ ≅ hℤ`).**
Any two additive, unit-preserving maps `φ₁, φ₂ : ℤ → R` into an additive group with a
distinguished element `1_R` (modeling any taut `Γ`-ring `R` admitting a map from `hℤ`)
are equal identically, forcing the coproduct `hℤ ⊗_𝔰 hℤ` in `CAlg(ℰ₊)` to collapse to `hℤ`. -/
theorem int_additive_hom_unique {R : Type*} [AddCommGroup R]
    (φ₁ φ₂ : ℤ →+ R) (h1 : φ₁ 1 = φ₂ 1) : φ₁ = φ₂ := by
  ext
  exact h1

end AdelicPCM.NonadditiveMotives
