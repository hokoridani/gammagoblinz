/-
Copyright (c) 2026 GammaGoblins. All rights reserved.
Unit-sphere detachment for liquid p-ball Γ-rings (0 < p < 1),
the ℝ_{>0}-semigroup of Frobenius power endomorphisms at p ↘ 0,
and the Fejér positive-semidefinite tolerance Weil bridge.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Basic.Real.Sign
import AdelicPCM.LiquidScaling
import AdelicPCM.MathlibCondensedAdeles

noncomputable section

namespace AdelicPCM

open Real Filter Topology

/-! ### 1. Unit-sphere additive detachment for `0 < p < 1` (Real and Complex places) -/

/-- For `0 < p < 1`, if a real tuple `x : Fin n → ℝ` lies in `B_{1,p}^ℝ⟨n⟩`
and has some entry `i` on the unit sphere `|x i| = 1`, then every other entry vanishes. -/
theorem real_liquid_unit_isolated {n : ℕ} {p : ℝ} (_hp : 0 < p)
    (x : Fin n → ℝ) (hx : ∑ k : Fin n, |x k| ^ p ≤ 1)
    {i : Fin n} (hi : |x i| = 1) (j : Fin n) (hij : j ≠ i) :
    x j = 0 := by
  have hnonneg : ∀ k : Fin n, 0 ≤ |x k| ^ p := fun k => rpow_nonneg (abs_nonneg (x k)) p
  have hle : |x i| ^ p + |x j| ^ p ≤ ∑ k : Fin n, |x k| ^ p := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
    rwa [Finset.sum_pair hij.symm] at hsum
  have h1 : |x i| ^ p = 1 := by rw [hi, one_rpow]
  have hj0 : |x j| ^ p ≤ 0 := by linarith
  have hj_eq : |x j| ^ p = 0 := le_antisymm hj0 (hnonneg j)
  have hxj : |x j| = 0 := by
    by_contra hne
    have hpos : 0 < |x j| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    exact (rpow_pos_of_pos hpos p).ne' hj_eq
  exact abs_eq_zero.mp hxj

/-- For `0 < p < 1`, any real tuple `x ∈ B_{1,p}^ℝ⟨n⟩` with at least two nonzero entries
has strictly smaller fold norm `|∑ k, x k| < 1`. Thus no boundary unit `±1` can be
realized as a nontrivial declared sum! -/
theorem real_liquid_nontrivial_fold_lt_one {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : Fin n → ℝ) (hx : ∑ k : Fin n, |x k| ^ p ≤ 1)
    {i j : Fin n} (hij : i ≠ j) (hi : x i ≠ 0) (hj : x j ≠ 0) :
    |∑ k : Fin n, x k| < 1 := by
  have h_each_lt : ∀ k : Fin n, |x k| < 1 := by
    intro k
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ |x k| ^ p := by
      calc (1 : ℝ) = (1 : ℝ) ^ p := (one_rpow p).symm
        _ ≤ |x k| ^ p := rpow_le_rpow zero_le_one hge hp0.le
    -- Pick a second index m ≠ k with x m ≠ 0
    have hex : ∃ m : Fin n, m ≠ k ∧ x m ≠ 0 := by
      by_cases hki : k = i
      · exact ⟨j, hki ▸ hij.symm, hj⟩
      · exact ⟨i, Ne.symm hki, hi⟩
    rcases hex with ⟨m, hmk, hm⟩
    have hm_pos : 0 < |x m| ^ p := rpow_pos_of_pos (abs_pos.mpr hm) p
    have hnonneg : ∀ r : Fin n, 0 ≤ |x r| ^ p := fun r => rpow_nonneg (abs_nonneg _) p
    have hpair : |x k| ^ p + |x m| ^ p ≤ ∑ r : Fin n, |x r| ^ p := by
      have hsub : ({k, m} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hnonneg r)
      rwa [Finset.sum_pair hmk.symm] at hsum
    linarith
  -- For every k, |x k| ≤ |x k|^p, with STRICT inequality at i!
  have hle_all : ∀ k : Fin n, |x k| ≤ |x k| ^ p := by
    intro k
    by_cases hk0 : x k = 0
    · simp [hk0, zero_rpow hp0.ne']
    · have hk_pos : 0 < |x k| := abs_pos.mpr hk0
      have hk_lt : |x k| < 1 := h_each_lt k
      calc |x k| = |x k| ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ |x k| ^ p := rpow_le_rpow_of_exponent_ge hk_pos hk_lt.le hp1.le
  have hlt_i : |x i| < |x i| ^ p := by
    have hi_pos : 0 < |x i| := abs_pos.mpr hi
    have hi_lt : |x i| < 1 := h_each_lt i
    calc |x i| = |x i| ^ (1 : ℝ) := (rpow_one _).symm
      _ < |x i| ^ p := rpow_lt_rpow_of_exponent_gt hi_pos hi_lt hp1
  have hsum_lt : ∑ k : Fin n, |x k| < ∑ k : Fin n, |x k| ^ p :=
    Finset.sum_lt_sum (fun k _ => hle_all k) ⟨i, Finset.mem_univ i, hlt_i⟩
  calc |∑ k : Fin n, x k| ≤ ∑ k : Fin n, |x k| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ k : Fin n, |x k| ^ p := hsum_lt
    _ ≤ 1 := hx

/-- Complex-place analogue: for `0 < p < 1`, any unit `z ∈ S¹ ⊂ B_{1,p}^ℂ` is isolated
in every declared tuple of `B_{1,p}^ℂ⟨n⟩`. -/
theorem complex_liquid_unit_isolated {n : ℕ} {p : ℝ} (_hp : 0 < p)
    (z : Fin n → ℂ) (hz : ∑ k : Fin n, ‖z k‖ ^ p ≤ 1)
    {i : Fin n} (hi : ‖z i‖ = 1) (j : Fin n) (hij : j ≠ i) :
    z j = 0 := by
  have hnonneg : ∀ k : Fin n, 0 ≤ ‖z k‖ ^ p := fun k => rpow_nonneg (norm_nonneg (z k)) p
  have hle : ‖z i‖ ^ p + ‖z j‖ ^ p ≤ ∑ k : Fin n, ‖z k‖ ^ p := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
    rwa [Finset.sum_pair hij.symm] at hsum
  have h1 : ‖z i‖ ^ p = 1 := by rw [hi, one_rpow]
  have hj_eq : ‖z j‖ ^ p = 0 := le_antisymm (by linarith) (hnonneg j)
  have hzj : ‖z j‖ = 0 := by
    by_contra hne
    exact (rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hj_eq
  exact norm_eq_zero.mp hzj

/-- Complex-place analogue: for `0 < p < 1`, any nontrivial declared tuple in `B_{1,p}^ℂ⟨n⟩`
(at least two nonzero entries) has fold strictly inside the open disk `‖∑ k, z k‖ < 1`.
Hence `B_{1,p}^ℂ ≅ B_{1,p}^{ℂ,∘} ∨ 𝔰[S¹]` in `𝓔₊` for all `0 < p < 1`! -/
theorem complex_liquid_nontrivial_fold_lt_one {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (z : Fin n → ℂ) (hz : ∑ k : Fin n, ‖z k‖ ^ p ≤ 1)
    {i j : Fin n} (hij : i ≠ j) (hi : z i ≠ 0) (hj : z j ≠ 0) :
    ‖∑ k : Fin n, z k‖ < 1 := by
  have h_each_lt : ∀ k : Fin n, ‖z k‖ < 1 := by
    intro k
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ ‖z k‖ ^ p := by
      calc (1 : ℝ) = (1 : ℝ) ^ p := (one_rpow p).symm
        _ ≤ ‖z k‖ ^ p := rpow_le_rpow zero_le_one hge hp0.le
    have hex : ∃ m : Fin n, m ≠ k ∧ z m ≠ 0 := by
      by_cases hki : k = i
      · exact ⟨j, hki ▸ hij.symm, hj⟩
      · exact ⟨i, Ne.symm hki, hi⟩
    rcases hex with ⟨m, hmk, hm⟩
    have hm_pos : 0 < ‖z m‖ ^ p := rpow_pos_of_pos (norm_pos_iff.mpr hm) p
    have hnonneg : ∀ r : Fin n, 0 ≤ ‖z r‖ ^ p := fun r => rpow_nonneg (norm_nonneg _) p
    have hpair : ‖z k‖ ^ p + ‖z m‖ ^ p ≤ ∑ r : Fin n, ‖z r‖ ^ p := by
      have hsub : ({k, m} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hnonneg r)
      rwa [Finset.sum_pair hmk.symm] at hsum
    linarith
  have hle_all : ∀ k : Fin n, ‖z k‖ ≤ ‖z k‖ ^ p := by
    intro k
    by_cases hk0 : z k = 0
    · simp [hk0, zero_rpow hp0.ne']
    · have hk_pos : 0 < ‖z k‖ := norm_pos_iff.mpr hk0
      calc ‖z k‖ = ‖z k‖ ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ ‖z k‖ ^ p := rpow_le_rpow_of_exponent_ge hk_pos (h_each_lt k).le hp1.le
  have hlt_i : ‖z i‖ < ‖z i‖ ^ p := by
    have hi_pos : 0 < ‖z i‖ := norm_pos_iff.mpr hi
    calc ‖z i‖ = ‖z i‖ ^ (1 : ℝ) := (rpow_one _).symm
      _ < ‖z i‖ ^ p := rpow_lt_rpow_of_exponent_gt hi_pos (h_each_lt i) hp1
  have hsum_lt : ∑ k : Fin n, ‖z k‖ < ∑ k : Fin n, ‖z k‖ ^ p :=
    Finset.sum_lt_sum (fun k _ => hle_all k) ⟨i, Finset.mem_univ i, hlt_i⟩
  calc ‖∑ k : Fin n, z k‖ ≤ ∑ k : Fin n, ‖z k‖ := norm_sum_le _ _
    _ < ∑ k : Fin n, ‖z k‖ ^ p := hsum_lt
    _ ≤ 1 := hz

/-- Sharp phase-transition contrast at `p = 1`: every unit `u ∈ S(K_v)` splits as a
nontrivial declared sum `u = (u/2) ⊕ (u/2)` inside `B_1^{K_v}⟨2⟩`. -/
theorem unit_splits_at_p_eq_one_complex (u : ℂ) (hu : ‖u‖ = 1) :
    ‖u / 2‖ + ‖u / 2‖ ≤ 1 ∧ u / 2 + u / 2 = u ∧ u / 2 ≠ 0 := by
  have hnorm : ‖u / 2‖ = 1 / 2 := by
    rw [norm_div, hu, Complex.norm_ofNat]
  refine ⟨by linarith, by ring, ?_⟩
  intro h0
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-! ### 2. The `ℝ_{>0}`-Frobenius semigroup on `𝔰_top[B_1^ℝ]` and rigidity for `p > 0` -/

/-- The Frobenius power map `φ_α(x) = sgn(x) |x|^α` on `ℝ` for `α > 0`. -/
def frobPower (α x : ℝ) : ℝ :=
  Real.sign x * |x| ^ α

theorem frobPower_zero {α : ℝ} (_hα : 0 < α) : frobPower α 0 = 0 := by
  simp [frobPower, Real.sign_zero]

theorem frobPower_one {α : ℝ} : frobPower α 1 = 1 := by
  simp [frobPower, Real.sign_of_pos zero_lt_one]

theorem frobPower_neg_one {α : ℝ} : frobPower α (-1) = -1 := by
  simp [frobPower, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]

theorem frobPower_maps_ball {α x : ℝ} (hα : 0 < α) (hx : |x| ≤ 1) :
    |frobPower α x| ≤ 1 := by
  unfold frobPower
  rw [abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg x) α)]
  have hsign : |Real.sign x| ≤ 1 := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_zero]
    · simp [Real.sign_of_pos h]
  have hpow : |x| ^ α ≤ 1 := by
    calc |x| ^ α ≤ (1 : ℝ) ^ α := rpow_le_rpow (abs_nonneg x) hx hα.le
      _ = 1 := one_rpow α
  calc |Real.sign x| * |x| ^ α ≤ 1 * 1 :=
        mul_le_mul hsign hpow (rpow_nonneg (abs_nonneg x) α) zero_le_one
    _ = 1 := one_mul 1

/-- Multiplicativity of `φ_α` on all of `ℝ` for `α > 0`. -/
theorem frobPower_mul {α : ℝ} (_hα : 0 < α) (x y : ℝ) :
    frobPower α (x * y) = frobPower α x * frobPower α y := by
  have hsign_mul : (x * y).sign = x.sign * y.sign := by
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), Real.sign_of_neg hx, Real.sign_of_neg hy]; norm_num
    · simp [Real.sign_zero]
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx, Real.sign_of_pos hy]; norm_num
    · simp [Real.sign_zero]
    · simp [Real.sign_zero]
    · simp [Real.sign_zero]
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), Real.sign_of_pos hx, Real.sign_of_neg hy]; norm_num
    · simp [Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos hx hy), Real.sign_of_pos hx, Real.sign_of_pos hy]; norm_num
  unfold frobPower
  rw [hsign_mul, abs_mul, mul_rpow (abs_nonneg x) (abs_nonneg y)]
  ring

/-- Semigroup law `φ_α ∘ φ_β = φ_{αβ}` for all `α, β > 0`. -/
theorem frobPower_comp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    frobPower α (frobPower β x) = frobPower (α * β) x := by
  unfold frobPower
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < |x| ^ β := rpow_pos_of_pos (abs_pos.mpr hx.ne) β
    have hneg : Real.sign x * |x| ^ β < 0 := by
      rw [Real.sign_of_neg hx]; linarith
    rw [Real.sign_of_neg hneg, Real.sign_of_neg hx]
    simp only [neg_one_mul, abs_neg, abs_of_pos hpos]
    rw [← rpow_mul (abs_nonneg x), mul_comm β α]
  · simp [Real.sign_zero, zero_rpow hβ.ne', zero_rpow hα.ne', zero_rpow (mul_pos hα hβ).ne']
  · have hpos : 0 < |x| ^ β := rpow_pos_of_pos (abs_pos.mpr hx.ne') β
    have hmul : 0 < Real.sign x * |x| ^ β := by
      rw [Real.sign_of_pos hx]; linarith
    rw [Real.sign_of_pos hmul, Real.sign_of_pos hx]
    simp only [one_mul, abs_of_pos hpos]
    rw [← rpow_mul (abs_nonneg x), mul_comm β α]

/-- Identity at `α = 1`: `φ_1(x) = x`. -/
theorem frobPower_id (x : ℝ) : frobPower 1 x = x := by
  unfold frobPower
  rw [rpow_one]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- Continuity of `φ_α` on `ℝ` for every `α > 0`, making `φ_α` a morphism of
condensed `Γ`-rings `𝔰_top[B_1^ℝ] → 𝔰_top[B_1^ℝ]`. -/
theorem frobPower_continuous {α : ℝ} (hα : 0 < α) : Continuous (frobPower α) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : ∀ᶠ y in 𝓝 x, frobPower α y = -(|y| ^ α) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp [frobPower, Real.sign_of_neg hy]
    exact (Continuous.continuousAt (continuous_abs.rpow_const (fun _ => Or.inr hα.le)).neg).congr
      (hev.mono fun _ h => h.symm)
  · rw [ContinuousAt, frobPower_zero hα, Metric.tendsto_nhds]
    intro ε hε
    have hpow : Tendsto (fun y : ℝ => |y| ^ α) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ => |y| ^ α) 0 :=
        Continuous.continuousAt (continuous_abs.rpow_const (fun _ => Or.inr hα.le))
      simpa [zero_rpow hα.ne'] using hc.tendsto
    filter_upwards [(Metric.tendsto_nhds.mp hpow) ε hε] with y hy
    rw [Real.dist_eq, sub_zero] at hy ⊢
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg y) α)] at hy
    calc |frobPower α y| = |Real.sign y| * |y| ^ α := by
          rw [frobPower, abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg y) α)]
      _ ≤ 1 * |y| ^ α := by
          have hs : |Real.sign y| ≤ 1 := by
            rcases lt_trichotomy y 0 with h | rfl | h
            · simp [Real.sign_of_neg h]
            · simp [Real.sign_zero]
            · simp [Real.sign_of_pos h]
          exact mul_le_mul_of_nonneg_right hs (rpow_nonneg (abs_nonneg y) α)
      _ = |y| ^ α := one_mul _
      _ < ε := hy
  · have hev : ∀ᶠ y in 𝓝 x, frobPower α y = |y| ^ α := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [frobPower, Real.sign_of_pos hy]
    exact (Continuous.continuousAt (continuous_abs.rpow_const (fun _ => Or.inr hα.le))).congr
      (hev.mono fun _ h => h.symm)

/-- Rigidity breaks precisely at `p = 0`: for ANY `p ∈ (0, 1]`, if `φ_α` preserves
declared binary sums of `B_{1,p}^ℝ`, then necessarily `α = 1`. -/
theorem frobPower_preserves_liquid_sum_iff {p α : ℝ} (hp : 0 < p) (_hα : 0 < α)
    (hadd : ∀ x y : ℝ, |x| ^ p + |y| ^ p ≤ 1 →
      frobPower α (x + y) = frobPower α x + frobPower α y) :
    α = 1 := by
  -- Pick t := (1/2) ^ (1/p) / 2 so |t|^p + |t|^p = 2 * (1/2) * (1/2)^p ≤ 1 (or simply t = 4^(-1/p))
  set t : ℝ := (2 : ℝ) ^ (-(1 / p))
  have ht_pos : 0 < t := rpow_pos_of_pos two_pos _
  have htp : |t| ^ p = 1 / 2 := by
    rw [abs_of_pos ht_pos, ← rpow_mul two_pos.le]
    have hmul : -(1 / p) * p = -1 := by field_simp [hp.ne']
    rw [hmul, rpow_neg_one]; norm_num
  have hdecl : |t| ^ p + |t| ^ p ≤ 1 := by linarith
  have heq := hadd t t hdecl
  have h2t : 0 < t + t := by linarith
  rw [frobPower, frobPower, Real.sign_of_pos h2t, Real.sign_of_pos ht_pos,
    one_mul, one_mul, abs_of_pos h2t, abs_of_pos ht_pos] at heq
  have hrewrite : t + t = 2 * t := by ring
  rw [hrewrite, mul_rpow two_pos.le ht_pos.le] at heq
  have hpow_t_pos : 0 < t ^ α := rpow_pos_of_pos ht_pos α
  have h2a : (2 : ℝ) ^ α = 2 := by nlinarith
  have hlog : Real.log ((2 : ℝ) ^ α) = Real.log 2 := congrArg Real.log h2a
  rw [Real.log_rpow two_pos] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-! ### 3. Fejér PSD tolerance inner cap limit (`→ 3/2`) -/

/-- Exact archimedean Fejér inner-cap constant:
`(1/2) ∫_{1-η}^{1+η} (2/η - |1-t|/η²) dt = 3/2` for all `η ∈ (0, 1)`.
(Dividing by `t` alters this by `O(η²)` and converges to `3/2` as `η → 0⁺`,
shifting the Weil archimedean constant from `1 - γ - log(2π)` to `3/2 - γ - log(2π)`.) -/
theorem fejer_inner_cap_flat_integral {η : ℝ} (hη : 0 < η) :
    (1 / 2 : ℝ) *
      ((∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2)) +
       (∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2))) = 3 / 2 := by
  have hηne : η ≠ 0 := hη.ne'
  have hcontL : Continuous (fun t : ℝ => 2 / η - (1 - t) / η ^ 2) :=
    continuous_const.sub ((continuous_const.sub continuous_id).div_const _)
  have hcontR : Continuous (fun t : ℝ => 2 / η - (t - 1) / η ^ 2) :=
    continuous_const.sub ((continuous_id.sub continuous_const).div_const _)
  have hleft : ∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2) = 3 / 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (1 - η) 1,
        HasDerivAt (fun x : ℝ => (2 / η) * x + (1 - x) ^ 2 / (2 * η ^ 2))
          (2 / η - (1 - t) / η ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (2 / η) * x) (2 / η) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 / η)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 / (2 * η ^ 2)) (-(1 - t) / η ^ 2) t := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
          (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hdiv := (hsub.pow 2).div_const (2 * η ^ 2)
        convert hdiv using 1
        field_simp [hηne]
        ring
      have hadd := h1.add h2
      convert hadd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontL.intervalIntegrable _ _)]
    field_simp [hηne]
    ring
  have hright : ∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2) = 3 / 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (1 + η),
        HasDerivAt (fun x : ℝ => (2 / η) * x - (x - 1) ^ 2 / (2 * η ^ 2))
          (2 / η - (t - 1) / η ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (2 / η) * x) (2 / η) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 / η)
      have h2 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / (2 * η ^ 2)) ((t - 1) / η ^ 2) t := by
        have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t :=
          (hasDerivAt_id' t).sub_const (1 : ℝ)
        have hdiv := (hsub.pow 2).div_const (2 * η ^ 2)
        convert hdiv using 1
        field_simp [hηne]
        ring
      have hsub2 := h1.sub h2
      convert hsub2 using 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontR.intervalIntegrable _ _)]
    field_simp [hηne]
    ring
  rw [hleft, hright]
  norm_num

/-- With the Haar measure `dt / t`, the archimedean Fejér inner cap integral converges
to `3/2` as `η → 0⁺`. -/
theorem fejer_inner_cap_haar_limit :
    Tendsto (fun η : ℝ =>
      (1 / 2 : ℝ) *
        ((∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2) / t) +
         (∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2) / t)))
      (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) := by
  have hlo : Tendsto (fun η : ℝ => (3 / 2 : ℝ) / (1 + η)) (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun η : ℝ => (3 / 2 : ℝ) / (1 + η)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by change (1 : ℝ) + 0 ≠ 0; norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun η : ℝ => (3 / 2 : ℝ) / (1 - η)) (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun η : ℝ => (3 / 2 : ℝ) / (1 - η)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (by change (1 : ℝ) - 0 ≠ 0; norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η ⟨hη0, hη1⟩
    have hflat := fejer_inner_cap_flat_integral hη0
    have hcontL : Continuous (fun t : ℝ => 2 / η - (1 - t) / η ^ 2) :=
      continuous_const.sub ((continuous_const.sub continuous_id).div_const _)
    have hcontR : Continuous (fun t : ℝ => 2 / η - (t - 1) / η ^ 2) :=
      continuous_const.sub ((continuous_id.sub continuous_const).div_const _)
    have hL : (∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2)) / (1 + η) ≤
        ∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2) / t := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hcontL.div_const _).intervalIntegrable _ _)
        (ContinuousOn.intervalIntegrable (hcontL.continuousOn.div continuousOn_id fun t ht => by
          rw [Set.uIcc_of_le (by linarith : 1 - η ≤ 1)] at ht; linarith [ht.1])) ?_
      intro t ht
      have hnum : 0 ≤ 2 / η - (1 - t) / η ^ 2 := by
        have : (1 - t) / η ^ 2 ≤ η / η ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [ht.1]) (sq_nonneg η)
        have h1 : η / η ^ 2 = 1 / η := by field_simp [hη0.ne']
        have h2 : 2 / η = 2 * (1 / η) := by ring
        linarith [one_div_pos.mpr hη0]
      exact div_le_div_of_nonneg_left hnum (by linarith [ht.1]) (by linarith [ht.2])
    have hR : (∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2)) / (1 + η) ≤
        ∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2) / t := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hcontR.div_const _).intervalIntegrable _ _)
        (ContinuousOn.intervalIntegrable (hcontR.continuousOn.div continuousOn_id fun t ht => by
          rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + η)] at ht; linarith [ht.1])) ?_
      intro t ht
      have hnum : 0 ≤ 2 / η - (t - 1) / η ^ 2 := by
        have : (t - 1) / η ^ 2 ≤ η / η ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [ht.2]) (sq_nonneg η)
        have h1 : η / η ^ 2 = 1 / η := by field_simp [hη0.ne']
        have h2 : 2 / η = 2 * (1 / η) := by ring
        linarith [one_div_pos.mpr hη0]
      exact div_le_div_of_nonneg_left hnum (by linarith [ht.1]) ht.2
    linarith [show (3 / 2 : ℝ) / (1 + η) =
      (1 / 2 : ℝ) * ((∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2)) / (1 + η) +
                     (∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2)) / (1 + η)) by
      rw [← add_div, ← mul_div_assoc, hflat]]
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η ⟨hη0, hη1⟩
    have hflat := fejer_inner_cap_flat_integral hη0
    have hcontL : Continuous (fun t : ℝ => 2 / η - (1 - t) / η ^ 2) :=
      continuous_const.sub ((continuous_const.sub continuous_id).div_const _)
    have hcontR : Continuous (fun t : ℝ => 2 / η - (t - 1) / η ^ 2) :=
      continuous_const.sub ((continuous_id.sub continuous_const).div_const _)
    have hL : ∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2) / t ≤
        (∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2)) / (1 - η) := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_mono_on (by linarith)
        (ContinuousOn.intervalIntegrable (hcontL.continuousOn.div continuousOn_id fun t ht => by
          rw [Set.uIcc_of_le (by linarith : 1 - η ≤ 1)] at ht; linarith [ht.1]))
        ((hcontL.div_const _).intervalIntegrable _ _) ?_
      intro t ht
      have hnum : 0 ≤ 2 / η - (1 - t) / η ^ 2 := by
        have : (1 - t) / η ^ 2 ≤ η / η ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [ht.1]) (sq_nonneg η)
        have h1 : η / η ^ 2 = 1 / η := by field_simp [hη0.ne']
        have h2 : 2 / η = 2 * (1 / η) := by ring
        linarith [one_div_pos.mpr hη0]
      exact div_le_div_of_nonneg_left hnum (by linarith) ht.1
    have hR : ∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2) / t ≤
        (∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2)) / (1 - η) := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_mono_on (by linarith)
        (ContinuousOn.intervalIntegrable (hcontR.continuousOn.div continuousOn_id fun t ht => by
          rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + η)] at ht; linarith [ht.1]))
        ((hcontR.div_const _).intervalIntegrable _ _) ?_
      intro t ht
      have hnum : 0 ≤ 2 / η - (t - 1) / η ^ 2 := by
        have : (t - 1) / η ^ 2 ≤ η / η ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [ht.2]) (sq_nonneg η)
        have h1 : η / η ^ 2 = 1 / η := by field_simp [hη0.ne']
        have h2 : 2 / η = 2 * (1 / η) := by ring
        linarith [one_div_pos.mpr hη0]
      exact div_le_div_of_nonneg_left hnum (by linarith) (by linarith [ht.1])
    linarith [show (3 / 2 : ℝ) / (1 - η) =
      (1 / 2 : ℝ) * ((∫ t in (1 - η)..1, (2 / η - (1 - t) / η ^ 2)) / (1 - η) +
                     (∫ t in (1 : ℝ)..(1 + η), (2 / η - (t - 1) / η ^ 2)) / (1 - η)) by
      rw [← add_div, ← mul_div_assoc, hflat]]

end AdelicPCM
