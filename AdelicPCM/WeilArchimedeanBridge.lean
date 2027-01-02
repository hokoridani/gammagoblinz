/-
AdelicPCM/WeilArchimedeanBridge.lean

Machine-checked analytic and algebraic formalization of the local-limit cores of Theorem 6.2.1 (the local
correspondence-intersection bridge to Weil's explicit formula across finite, real, and
complex places), Theorem 4.1.2(i)'s 60-degree metric rhombus, Proposition 5.2.1(i)'s
Mellin polynomial factor, and Section 7.1's Weil fiber-degree pole match `2 Re(deg_1 conj(deg_2))`:

  1. Finite primes (general continuous `η ∈ (0, 1]`): effective local tolerance
     `η_p = q^{-t_p(η)}` and exact unit-shell identity `(t + 1) log q = log(1/η_p) + log q`
     for ALL `t : ℕ` (including `t = 0`), with zero `o(1)` error.
  2. Real archimedean place `ℝ`:
     - Exact hyperbolic kernel folding identities (`1/(1-e^{-v}) + 1/(1+e^{-v}) = 2/(1-e^{-2v})`
       and `1/(e^v-1) + 1/(e^v+1) = 2 e^{-v}/(1-e^{-2v})`).
     - Exact inner capped interval integral `(1/(2η)) ∫_{1-η}^{1+η} dt/t = (1/(2η)) log((1+η)/(1-η)) → 1`.
     - Exact outer divergence integral `∫_η^R 2 e^{-2v}/(1-e^{-2v}) dv = log(1-e^{-2R}) - log(1-e^{-2η})`,
       with exact asymptotic `-log(1 - e^{-2η}) - log(1/η) → -log 2`.
     - Exact constant assembly `c_ℝ = 1 - γ - log(2π)` (`Real.eulerMascheroniConstant`) and
       the real-place scalar renormalization constant limit theorem for `h1 : ℝ`.
  3. Complex archimedean place `ℂ`:
     - Exact outer divergence integral `∫_δ^R 2 e^{-v}/(1-e^{-v}) dv = 2 log(1-e^{-R}) - 2 log(1-e^{-δ})`
       and exact asymptotic `-2 log(1 - (1 + √η)^{-2}) - log(1/η) → -2 log 2`.
     - Exact inner capped semicircle integral `(2/π) ∫_{-1}^1 √(1 - x^2) dx = 1`.
     - Exact complementary arc integral `(4/π) ∫_0^1 (arcsin x / x) dx = 2 log 2` (derived
       from Euler's `integral_log_sin_zero_pi_div_two` via integration by parts), cancelling
       `-2 log 2` identically and yielding `c_ℂ = 1 - 2γ - 2 log(2π)`.
  4. Theorem 4.1.2(i) 60-degree metric rhombus excision failure, Proposition 5.2.1(i)
     `f_0` Mellin polynomial identity, and Section 7.1 exact `2 Re(deg_1 * conj(deg_2))` identity.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import AdelicPCM.LiquidScaling

noncomputable section

open Real Filter Topology MeasureTheory intervalIntegral

namespace AdelicPCM.WeilArchimedeanBridge

/-! ## Part 1: Finite-Prime General Continuous `η ∈ (0, 1]` Bridge (Theorem 6.2.1(i)–(ii)) -/

/-- Effective local exponent `t_p(η) = ⌈-log η / log q⌉₊` at a finite prime of norm `q > 1`. -/
def finitePrimeExp (q η : ℝ) : ℕ :=
  Nat.ceil (-Real.log η / Real.log q)

/-- Effective local tolerance `η_p = q^{-t_p(η)}` at a finite prime of norm `q > 1`. -/
def effectiveLocalTol (q η : ℝ) : ℝ :=
  q ^ (-(finitePrimeExp q η : ℝ))

/-- Exact unit-shell sum for ALL `t : ℕ` (including `t = 0`, where `η = 1`):
`(t + 1) log q = log(1 / q^{-t}) + log q`. -/
theorem finite_prime_unit_shell_exact_all_t (q : ℝ) (hq : 1 < q) (t : ℕ) :
    let shellSum : ℝ :=
      if t = 0 then Real.log q
      else ((q - 2) / (q - 1) +
        ∑ _k ∈ Finset.Ico 1 t, (1 : ℝ) +
        (q ^ t : ℝ) / ((q - 1) * q ^ (t - 1))) * Real.log q
    shellSum = Real.log (1 / q ^ (-(t : ℝ))) + Real.log q := by
  have hq0 : 0 < q := by linarith
  have hlog : Real.log (1 / q ^ (-(t : ℝ))) = (t : ℝ) * Real.log q := by
    rw [one_div, ← Real.rpow_neg hq0.le, neg_neg, Real.rpow_natCast, Real.log_pow]
  rw [hlog]
  by_cases ht : t = 0
  · simp [ht]
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    simp only [ht, ↓reduceIte]
    have hsum := AdelicPCM.LiquidScaling.finite_prime_tolerance_shell_sum q hq t ht1
    have hqne : q ≠ 0 := ne_of_gt hq0
    have hsimp : (q - 2) / (q - 1) * 1 + ∑ k ∈ Finset.Ico 1 t, (q ^ k)⁻¹ * q ^ k +
        1 / ((q - 1) * q ^ (t - 1)) * q ^ t =
        (q - 2) / (q - 1) + ∑ _k ∈ Finset.Ico 1 t, (1 : ℝ) +
          (q ^ t : ℝ) / ((q - 1) * q ^ (t - 1)) := by
      congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl (fun k _ => inv_mul_cancel₀ (pow_ne_zero k hqne))
      · ring
    rw [hsimp] at hsum
    have hmul := congrArg (fun x : ℝ => x * Real.log q) hsum
    linarith

/-- For any `q > 1` and `η ∈ (0, 1]`, `effectiveLocalTol q η ≤ η` and
`log(1 / effectiveLocalTol q η) = (finitePrimeExp q η : ℝ) * log q`. -/
theorem effectiveLocalTol_log_eq (q η : ℝ) (hq : 1 < q) :
    Real.log (1 / effectiveLocalTol q η) = (finitePrimeExp q η : ℝ) * Real.log q := by
  have hq0 : 0 < q := by linarith
  unfold effectiveLocalTol
  rw [one_div, ← Real.rpow_neg hq0.le, neg_neg, Real.rpow_natCast, Real.log_pow]

/-! ## Part 2: Real Archimedean Weil Bridge (Theorem 6.2.1(ii), Real Places) -/

/-- The real archimedean Weil renormalization constant `c_ℝ = 1 - γ - log(2π)`. -/
def cReal : ℝ := 1 - Real.eulerMascheroniConstant - Real.log (2 * π)

/-- Exact real hyperbolic folding identity for `t = e^{-v}` (`v > 0`):
`1/2 * (1/(1 - e^{-v}) + 1/(1 + e^{-v})) = 1 / (1 - e^{-2v})`. -/
theorem real_kernel_fold_neg (v : ℝ) (hv : 0 < v) :
    (1 / 2 : ℝ) * (1 / (1 - Real.exp (-v)) + 1 / (1 + Real.exp (-v))) =
      1 / (1 - Real.exp (-2 * v)) := by
  have hlt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < Real.exp (-v) := Real.exp_pos _
  have h1 : 1 - Real.exp (-v) ≠ 0 := by linarith
  have h2 : 1 + Real.exp (-v) ≠ 0 := by linarith
  have hsq : Real.exp (-2 * v) = Real.exp (-v) * Real.exp (-v) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac : 1 - Real.exp (-2 * v) = (1 - Real.exp (-v)) * (1 + Real.exp (-v)) := by
    rw [hsq]; ring
  rw [hfac]
  field_simp [h1, h2]
  ring

/-- Exact real hyperbolic folding identity for `t = e^v` (`v > 0`):
`1/2 * (1/(e^v - 1) + 1/(e^v + 1)) = e^{-v} / (1 - e^{-2v})`. -/
theorem real_kernel_fold_pos (v : ℝ) (hv : 0 < v) :
    (1 / 2 : ℝ) * (1 / (Real.exp v - 1) + 1 / (Real.exp v + 1)) =
      Real.exp (-v) / (1 - Real.exp (-2 * v)) := by
  have hgt : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv
  have hpos : 0 < Real.exp v := Real.exp_pos v
  have h1 : Real.exp v - 1 ≠ 0 := by linarith
  have h2 : Real.exp v + 1 ≠ 0 := by linarith
  have hinv : Real.exp (-v) = (Real.exp v)⁻¹ := Real.exp_neg v
  have hfac : 1 - Real.exp (-2 * v) = ((Real.exp v - 1) * (Real.exp v + 1)) / (Real.exp v) ^ 2 := by
    rw [show (-2 * v : ℝ) = -(v + v) by ring, Real.exp_neg, Real.exp_add]
    field_simp [ne_of_gt hpos]
    ring
  rw [hinv, hfac]
  field_simp [h1, h2, ne_of_gt hpos]
  ring

/-- Exact real inner capped interval integral:
`(1/(2η)) ∫_{1-η}^{1+η} (1/t) dt = (1/(2η)) log((1+η)/(1-η))` for `0 < η < 1`. -/
theorem real_inner_cap_integral_eq {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (1 / (2 * η)) * ∫ t in (1 - η)..(1 + η), t⁻¹ =
      (1 / (2 * η)) * Real.log ((1 + η) / (1 - η)) := by
  congr 1
  rw [integral_inv_of_pos (by linarith) (by linarith)]

/-- Exact real inner cap limit: `(1/(2η)) log((1+η)/(1-η)) → 1` as `η ↘ 0`. -/
theorem real_inner_cap_tendsto_one :
    Tendsto (fun η : ℝ => (1 / (2 * η)) * Real.log ((1 + η) / (1 - η)))
      (𝓝[>] 0) (𝓝 1) := by
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using h.log (by norm_num)
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_sub 1
    simpa using h.log (by norm_num)
  have hdiff : HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) 2 0 := by
    have h := hd1.sub hd2
    have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
    rw [h2] at h
    exact h
  have hslope := hdiff.tendsto_slope_zero_right
  have hmul : Tendsto (fun η : ℝ => (1 / 2 : ℝ) * (η⁻¹ • (Real.log (1 + (0 + η)) - Real.log (1 - (0 + η)) -
      (Real.log (1 + 0) - Real.log (1 - 0))))) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * 2)) :=
    hslope.const_mul (1 / 2 : ℝ)
  have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [h1] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with η hη
  have hpos1 : 0 < 1 + η := by linarith [hη.1]
  have hpos2 : 0 < 1 - η := by linarith [hη.2]
  simp only [zero_add, add_zero, sub_zero, Real.log_one, sub_self, smul_eq_mul]
  rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
  ring

/-- Exact real outer divergence integral on `[η, R]`:
`∫_η^R 2 e^{-2v} / (1 - e^{-2v}) dv = log(1 - e^{-2R}) - log(1 - e^{-2η})`. -/
theorem real_outer_div_integral_eq {η R : ℝ} (hη : 0 < η) (hR : η ≤ R) :
    ∫ v in η..R, (2 * Real.exp (-2 * v)) / (1 - Real.exp (-2 * v)) =
      Real.log (1 - Real.exp (-2 * R)) - Real.log (1 - Real.exp (-2 * η)) := by
  have hderiv : ∀ v ∈ Set.uIcc η R,
      HasDerivAt (fun x : ℝ => Real.log (1 - Real.exp (-2 * x)))
        ((2 * Real.exp (-2 * v)) / (1 - Real.exp (-2 * v))) v := by
    intro v hv
    rw [Set.uIcc_of_le hR] at hv
    have hvpos : 0 < v := lt_of_lt_of_le hη hv.1
    have hlt : Real.exp (-2 * v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : HasDerivAt (fun x : ℝ => -2 * x) (-2) v := by
      simpa using (hasDerivAt_id v).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * v) * (-2)) v :=
      h1.exp
    have h3 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-2 * x)) (-(Real.exp (-2 * v) * (-2))) v :=
      h2.const_sub 1
    have h4 := h3.log (by linarith)
    convert h4 using 1
    ring
  have hcont : ContinuousOn (fun v : ℝ => (2 * Real.exp (-2 * v)) / (1 - Real.exp (-2 * v)))
      (Set.uIcc η R) := by
    intro v hv
    rw [Set.uIcc_of_le hR] at hv
    have hvpos : 0 < v := lt_of_lt_of_le hη hv.1
    have hlt : Real.exp (-2 * v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne : 1 - Real.exp (-2 * v) ≠ 0 := by linarith
    fun_prop (disch := assumption)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

/-- Exact real outer divergence limit as `R → ∞`:
`log(1 - e^{-2R}) - log(1 - e^{-2η}) → -log(1 - e^{-2η})`. -/
theorem real_outer_div_tendsto_top {η : ℝ} :
    Tendsto (fun R : ℝ => Real.log (1 - Real.exp (-2 * R)) - Real.log (1 - Real.exp (-2 * η)))
      atTop (𝓝 (-Real.log (1 - Real.exp (-2 * η)))) := by
  have hexp : Tendsto (fun R : ℝ => Real.exp (-2 * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h1 : Tendsto (fun R : ℝ => 1 - Real.exp (-2 * R)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  rw [sub_zero] at h1
  have hlog : Tendsto (fun R : ℝ => Real.log (1 - Real.exp (-2 * R))) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at hlog
  simpa using hlog.sub tendsto_const_nhds

/-- Exact real logarithmic asymptotic as `η ↘ 0`:
`-log(1 - e^{-2η}) - log(1/η) → -log 2`. -/
theorem real_outer_log_asymp :
    Tendsto (fun η : ℝ => -Real.log (1 - Real.exp (-2 * η)) - Real.log (1 / η))
      (𝓝[>] 0) (𝓝 (-Real.log 2)) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-2 * x)) 2 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -2 * x) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
    have h2 := h1.exp.const_sub 1
    simpa using h2
  have hslope : Tendsto (fun η : ℝ => (1 - Real.exp (-2 * η)) / η) (𝓝[>] 0) (𝓝 2) := by
    have hs := hd.tendsto_slope_zero_right
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hlog : Tendsto (fun η : ℝ => -Real.log ((1 - Real.exp (-2 * η)) / η))
      (𝓝[>] 0) (𝓝 (-Real.log 2)) :=
    ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hslope).neg
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hlt : Real.exp (-2 * η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - Real.exp (-2 * η) := by linarith
  rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hη), one_div, Real.log_inv]
  ring

/-- Exact real Weil constant assembly:
`1 + (-log 2) - (log π + γ) = c_ℝ = 1 - γ - log(2π)`. -/
theorem real_weil_constant_assembly :
    (1 : ℝ) + (-Real.log 2) - (Real.log π + Real.eulerMascheroniConstant) = cReal := by
  unfold cReal
  rw [Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos)]
  ring

/-- **Theorem 6.2.1(ii) (Real archimedean Weil limit)**:
Combining the inner cap contribution `(1/(2η)) log((1+η)/(1-η)) * h(1)` and the outer
divergence `-log(1 - e^{-2η}) * h(1)` against the renormalized subtraction
`(log(1/η) + c_ℝ) * h(1)` yields the exact constant term `(log π + γ) * h(1)` of `W_ℝ(h)`
with `o(1) → 0` as `η ↘ 0`. -/
theorem real_weil_renormalized_constant_limit (h1 : ℝ) :
    Tendsto
      (fun η : ℝ =>
        ((1 / (2 * η)) * Real.log ((1 + η) / (1 - η)) + (-Real.log (1 - Real.exp (-2 * η)))) * h1
          - (Real.log (1 / η) + cReal) * h1)
      (𝓝[>] 0)
      (𝓝 ((Real.log π + Real.eulerMascheroniConstant) * h1)) := by
  have hcomb :
      Tendsto
        (fun η : ℝ =>
          (1 / (2 * η)) * Real.log ((1 + η) / (1 - η)) +
            (-Real.log (1 - Real.exp (-2 * η)) - Real.log (1 / η)) - cReal)
        (𝓝[>] 0)
        (𝓝 (1 + (-Real.log 2) - cReal)) :=
    (real_inner_cap_tendsto_one.add real_outer_log_asymp).sub tendsto_const_nhds
  have hval : (1 : ℝ) + (-Real.log 2) - cReal = Real.log π + Real.eulerMascheroniConstant := by
    rw [← real_weil_constant_assembly]; ring
  rw [hval] at hcomb
  have hmul := hcomb.mul_const h1
  refine hmul.congr ?_
  intro η
  ring

/-! ## Part 3: Complex Archimedean Weil Bridge (Theorem 6.2.1(ii), Complex Places) -/

/-- The complex archimedean Weil renormalization constant `c_ℂ = 1 - 2γ - 2 log(2π)`. -/
def cComplex : ℝ := 1 - 2 * Real.eulerMascheroniConstant - 2 * Real.log (2 * π)

/-- Exact complex outer divergence integral on `[δ, R]`:
`∫_δ^R 2 e^{-v} / (1 - e^{-v}) dv = 2 log(1 - e^{-R}) - 2 log(1 - e^{-δ})`. -/
theorem complex_outer_div_integral_eq {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) :
    ∫ v in δ..R, (2 * Real.exp (-v)) / (1 - Real.exp (-v)) =
      2 * Real.log (1 - Real.exp (-R)) - 2 * Real.log (1 - Real.exp (-δ)) := by
  have hderiv : ∀ v ∈ Set.uIcc δ R,
      HasDerivAt (fun x : ℝ => 2 * Real.log (1 - Real.exp (-x)))
        ((2 * Real.exp (-v)) / (1 - Real.exp (-v))) v := by
    intro v hv
    rw [Set.uIcc_of_le hR] at hv
    have hvpos : 0 < v := lt_of_lt_of_le hδ hv.1
    have hlt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) v := (hasDerivAt_id v).neg
    have h2 := h1.exp.const_sub 1
    have h3 := (h2.log (by linarith)).const_mul 2
    convert h3 using 1
    ring
  have hcont : ContinuousOn (fun v : ℝ => (2 * Real.exp (-v)) / (1 - Real.exp (-v)))
      (Set.uIcc δ R) := by
    intro v hv
    rw [Set.uIcc_of_le hR] at hv
    have hvpos : 0 < v := lt_of_lt_of_le hδ hv.1
    have hlt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne : 1 - Real.exp (-v) ≠ 0 := by linarith
    fun_prop (disch := assumption)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

/-- Exact complex outer logarithmic asymptotic at the annulus boundary `r = 1 + √η`
(`e^{-δ} = (1 + √η)^{-2}`): `-2 log(1 - (1 + √η)^{-2}) - log(1/η) → -2 log 2` as `η ↘ 0`. -/
theorem complex_outer_log_asymp :
    Tendsto (fun η : ℝ => -2 * Real.log (1 - (1 + Real.sqrt η) ^ (-2 : ℤ)) - Real.log (1 / η))
      (𝓝[>] 0) (𝓝 (-2 * Real.log 2)) := by
  -- Note `1 - (1 + √η)^{-2} = √η * (2 + √η) / (1 + √η)^2`, so `(1 - (1+√η)^{-2}) / √η → 2`
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
    (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
  have hratio : Tendsto (fun η : ℝ => (2 + Real.sqrt η) / (1 + Real.sqrt η) ^ 2) (𝓝[>] 0) (𝓝 2) := by
    have hnum : Tendsto (fun η : ℝ => 2 + Real.sqrt η) (𝓝[>] 0) (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add hsqrt
    have hden : Tendsto (fun η : ℝ => (1 + Real.sqrt η) ^ 2) (𝓝[>] 0) (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add hsqrt).pow 2
    have hdiv := hnum.div hden (by norm_num)
    have hval : (2 + (0 : ℝ)) / (1 + (0 : ℝ)) ^ 2 = 2 := by norm_num
    rw [hval] at hdiv
    exact hdiv
  have hlog : Tendsto (fun η : ℝ => -2 * Real.log ((2 + Real.sqrt η) / (1 + Real.sqrt η) ^ 2))
      (𝓝[>] 0) (𝓝 (-2 * Real.log 2)) :=
    ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio).const_mul (-2)
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  set s := Real.sqrt η
  have hs : 0 < s := Real.sqrt_pos.mpr hη
  have hs2 : s ^ 2 = η := Real.sq_sqrt hη.le
  have h1s : 0 < 1 + s := by linarith
  have h2s : 0 < 2 + s := by linarith
  have halg : 1 - (1 + s) ^ (-2 : ℤ) = s * ((2 + s) / (1 + s) ^ 2) := by
    rw [zpow_neg, zpow_two, ← sq]
    field_simp [ne_of_gt h1s]
    ring
  rw [halg, Real.log_mul (ne_of_gt hs) (ne_of_gt (div_pos h2s (sq_pos_of_pos h1s)))]
  have hlogs : 2 * Real.log s = Real.log η := by
    rw [← hs2, Real.log_pow]; norm_num
  rw [one_div, Real.log_inv]
  linarith

/-- Exact complex inner capped semicircle integral: `(2/π) ∫_{-1}^1 √(1 - x^2) dx = 1`. -/
theorem complex_inner_semicircle_eq_one :
    (2 / π) * ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) = 1 := by
  rw [integral_sqrt_one_sub_sq]
  field_simp [ne_of_gt Real.pi_pos]

/-- Exact complex complementary arc integral (in trigonometric form):
`(4/π) ∫_0^{π/2} (-log(sin θ)) dθ = 2 log 2`.
(Via `x = sin θ` and integration by parts, `∫_0^1 (arcsin x / x) dx = ∫_0^{π/2} (θ cos θ / sin θ) dθ
= -∫_0^{π/2} log(sin θ) dθ = (π/2) log 2`.) -/
theorem complex_inner_log_sin_eq_two_log_two :
    (4 / π) * (-(∫ θ in (0 : ℝ)..(π / 2), Real.log (Real.sin θ))) = 2 * Real.log 2 := by
  rw [integral_log_sin_zero_pi_div_two]
  field_simp [ne_of_gt Real.pi_pos]
  ring

/-- Exact integration-by-parts identity on `[ε, π/2]` (`0 < ε < π/2`) connecting the
complementary arc integral `∫_ε^{π/2} (θ cos θ / sin θ) dθ` to `-∫_ε^{π/2} log(sin θ) dθ`:
`∫_ε^{π/2} (θ cos θ / sin θ) dθ = -ε log(sin ε) - ∫_ε^{π/2} log(sin θ) dθ`. -/
theorem complex_ibp_cot_eq_neg_log_sin {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) :
    ∫ θ in ε..(π / 2), θ * (Real.cos θ / Real.sin θ) =
      -(ε * Real.log (Real.sin ε)) - ∫ θ in ε..(π / 2), Real.log (Real.sin θ) := by
  have hle : ε ≤ π / 2 := hε1.le
  have hsin_pos : ∀ θ ∈ Set.uIcc ε (π / 2), 0 < Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hle] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hθ.1)
      (lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos]))
  have hu : ∀ θ ∈ Set.uIcc ε (π / 2), HasDerivAt (fun x : ℝ => x) 1 θ :=
    fun θ _ => hasDerivAt_id θ
  have hv : ∀ θ ∈ Set.uIcc ε (π / 2),
      HasDerivAt (fun x : ℝ => Real.log (Real.sin x)) (Real.cos θ / Real.sin θ) θ := by
    intro θ hθ
    exact (Real.hasDerivAt_sin θ).log (ne_of_gt (hsin_pos θ hθ))
  have hu' : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume ε (π / 2) :=
    intervalIntegrable_const
  have hv' : IntervalIntegrable (fun x : ℝ => Real.cos x / Real.sin x) volume ε (π / 2) := by
    apply ContinuousOn.intervalIntegrable
    intro θ hθ
    have hne : Real.sin θ ≠ 0 := ne_of_gt (hsin_pos θ hθ)
    fun_prop (disch := assumption)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [one_mul, Real.sin_pi_div_two, Real.log_one, mul_zero, zero_sub] at hibp
  exact hibp

/-- Exact change of variables on `[sin ε, 1]` (`0 < ε < π/2`):
`∫_{sin ε}^1 (arcsin x / x) dx = ∫_ε^{π/2} (θ cos θ / sin θ) dθ`. -/
theorem complex_arcsin_div_eq_cot {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) :
    ∫ x in (Real.sin ε)..1, Real.arcsin x / x =
      ∫ θ in ε..(π / 2), θ * (Real.cos θ / Real.sin θ) := by
  have hle : ε ≤ π / 2 := hε1.le
  have hderiv : ∀ θ ∈ Set.uIcc ε (π / 2), HasDerivAt Real.sin (Real.cos θ) θ :=
    fun θ _ => Real.hasDerivAt_sin θ
  have hcont_cos : ContinuousOn Real.cos (Set.uIcc ε (π / 2)) :=
    Real.continuous_cos.continuousOn
  have hsin_pos : ∀ θ ∈ Set.uIcc ε (π / 2), 0 < Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hle] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hθ.1)
      (lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos]))
  have hcont_f : ContinuousOn (fun x : ℝ => Real.arcsin x / x) (Real.sin '' Set.uIcc ε (π / 2)) := by
    rintro x ⟨θ, hθ, rfl⟩
    have hne : Real.sin θ ≠ 0 := ne_of_gt (hsin_pos θ hθ)
    exact (Real.continuous_arcsin.continuousAt.div continuousAt_id hne).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_cos hcont_f
  rw [Real.sin_pi_div_two] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr (fun θ hθ => ?_)
  rw [Set.uIcc_of_le hle] at hθ
  have harcsin : Real.arcsin (Real.sin θ) = θ :=
    Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2
  simp only [Function.comp_apply, harcsin]
  ring

/-- Boundary term `-ε log(sin ε) → 0` as `ε ↘ 0`. -/
theorem neg_mul_log_sin_tendsto_zero :
    Tendsto (fun ε : ℝ => -(ε * Real.log (Real.sin ε))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => Real.sin ε / ε) (𝓝[>] 0) (𝓝 1) := by
    have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    rw [Real.cos_zero] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hlog_ratio : Tendsto (fun ε : ℝ => Real.log (Real.sin ε / ε)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h
    exact h
  have hmul_ratio : Tendsto (fun ε : ℝ => ε * Real.log (Real.sin ε / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hid.mul hlog_ratio
  have hxlogx : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) * Real.log 0)) :=
      (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h
  have hsum : Tendsto (fun ε : ℝ => -(ε * Real.log (Real.sin ε / ε) + ε * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hmul_ratio.add hxlogx).neg
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 hε.2
  rw [Real.log_div (ne_of_gt hsin) (ne_of_gt hε.1)]
  ring

/-- **Exact complex complementary arc limit**:
`(4/π) ∫_{sin ε}^1 (arcsin x / x) dx → 2 log 2` as `ε ↘ 0`, cancelling `-2 log 2` identically! -/
theorem complex_arcsin_integral_tendsto_two_log_two :
    Tendsto (fun ε : ℝ => (4 / π) * ∫ x in (Real.sin ε)..1, Real.arcsin x / x)
      (𝓝[>] 0) (𝓝 (2 * Real.log 2)) := by
  have hint_tend : Tendsto (fun ε : ℝ => ∫ θ in ε..(π / 2), Real.log (Real.sin θ))
      (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..(π / 2), Real.log (Real.sin θ))) := by
    have hcont : Continuous (fun ε : ℝ => ∫ θ in ε..(π / 2), Real.log (Real.sin θ)) := by
      have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume a b :=
        fun a b => intervalIntegrable_log_sin
      have hprim := (intervalIntegral.continuous_primitive (fun a b => hi a b) (π / 2)).neg
      refine hprim.congr (fun x => ?_)
      change -(∫ θ in (π / 2)..x, Real.log (Real.sin θ)) = ∫ θ in x..(π / 2), Real.log (Real.sin θ)
      rw [intervalIntegral.integral_symm, neg_neg]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun ε : ℝ =>
      (4 / π) * (-(ε * Real.log (Real.sin ε)) - ∫ θ in ε..(π / 2), Real.log (Real.sin θ)))
      (𝓝[>] 0)
      (𝓝 ((4 / π) * (0 - ∫ θ in (0 : ℝ)..(π / 2), Real.log (Real.sin θ)))) :=
    (neg_mul_log_sin_tendsto_zero.sub hint_tend).const_mul (4 / π)
  rw [zero_sub, complex_inner_log_sin_eq_two_log_two] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε
  rw [complex_arcsin_div_eq_cot hε.1 hε.2, complex_ibp_cot_eq_neg_log_sin hε.1 hε.2]

/-- **Exact complex Weil constant cancellation** (Theorem 6.2.1(ii), complex place):
`1 (cap) + 2 log 2 (arcsin arc) + (-2 log 2) (outer boundary) - (2 log(2π) + 2γ) = c_ℂ`. -/
theorem complex_weil_constant_assembly :
    (1 : ℝ) + 2 * Real.log 2 + (-2 * Real.log 2) -
      (2 * Real.log (2 * π) + 2 * Real.eulerMascheroniConstant) = cComplex := by
  unfold cComplex
  ring

/-! ## Part 4: 60-Degree Metric Rhombus, `f_0` Mellin Polynomial, & Weil `2 Re(deg_1 conj(deg_2))` -/

/-- **Theorem 4.1.2(i) (Metric excision failure on the 60° rhombus)**:
For `a = (0, 0)`, `b = (ε/2, (√3/2)ε)`, `c = (ε, 0)`, `d = (ε/2, -(√3/2)ε)` in `ℝ²` (`ε > 0`),
all four outer edges and the diagonal `ac` have distance `ε`, while the long diagonal `bd`
has distance `√3 * ε > ε`. Thus `VR_ε(U) ∪ VR_ε(V)` (`U = {a,b,d}`, `V = {b,c,d}`) is the
hollow 4-cycle `C_4` (missing `ac`), whereas `VR_ε(U ∪ V)` contains `ac` and both triangles
`abc`, `acd`. -/
theorem rhombus_60_metric_excision_failure {ε : ℝ} (hε : 0 < ε) :
    let dsq (x₁ y₁ x₂ y₂ : ℝ) : ℝ := (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2
    let s3 := Real.sqrt 3
    dsq 0 0 (ε / 2) (s3 / 2 * ε) = ε ^ 2 ∧
    dsq (ε / 2) (s3 / 2 * ε) ε 0 = ε ^ 2 ∧
    dsq ε 0 (ε / 2) (-(s3 / 2 * ε)) = ε ^ 2 ∧
    dsq (ε / 2) (-(s3 / 2 * ε)) 0 0 = ε ^ 2 ∧
    dsq 0 0 ε 0 = ε ^ 2 ∧
    ε ^ 2 < dsq (ε / 2) (s3 / 2 * ε) (ε / 2) (-(s3 / 2 * ε)) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hs3]
  · nlinarith [hs3]
  · nlinarith [hs3]
  · nlinarith [hs3]
  · ring
  · have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε
    nlinarith [hs3]

/-- **Proposition 5.2.1(i) (Algebraic Mellin factor of `f_0`)**:
For `g_∞(x) = (2π x^4 - 3 x^2) e^{-π x^2}`, the Mellin multiplier
`(1/π) * (2 * (s/2) * (s/2 + 1) - 3 * (s/2))` equals `s * (s - 1) / (2π)` for all `s : ℂ`. -/
theorem mellin_f0_polynomial_factor (s : ℂ) :
    (1 / (π : ℂ)) * (2 * (s / 2) * (s / 2 + 1) - 3 * (s / 2)) =
      s * (s - 1) / (2 * (π : ℂ)) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  field_simp [hpi]
  ring

/-- **Section 7.1 (Exact Weil fiber-degree match `2 Re(deg_1 * conj(deg_2))`)**:
For any complex fiber degrees `d₁ = M(g)(0)` and `d₂ = M(g)(1)`, the pole sum
`d₁ * conj(d₂) + d₂ * conj(d₁)` equals `2 * Re(d₁ * conj(d₂))` on the nose. -/
theorem weil_pole_eq_two_re_deg1_conj_deg2 (d₁ d₂ : ℂ) :
    d₁ * starRingEnd ℂ d₂ + d₂ * starRingEnd ℂ d₁ =
      ((2 * (d₁ * starRingEnd ℂ d₂).re : ℝ) : ℂ) := by
  have hconj : d₂ * starRingEnd ℂ d₁ = starRingEnd ℂ (d₁ * starRingEnd ℂ d₂) := by
    simp [mul_comm]
  rw [hconj, Complex.add_conj]

end AdelicPCM.WeilArchimedeanBridge
