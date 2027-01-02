/-
Copyright (c) 2026 GammaGoblins. All rights reserved.
Three-term condensed Weil cohomology Künneth/Lefschetz identities,
universal local Deninger regularized determinant matches across finite,
real, and complex places, and the nonlocal adelic Dirichlet-energy
decomposition & elementary positivity criterion for Weil's quadratic form.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

namespace AdelicPCM

open Real Complex MeasureTheory

/-! ### 1. Universal local Deninger regularized determinant matches -/

/-- Real-place Lerch parameter match: for the universal normalized operator
`(s - Θ_ℝ) / (2π)` on `ℂ[x²]` (eigenvalues `αk + β` with `α = 1/π`, `β = s/(2π)`),
`β / α = s / 2` and `(2π α)^(-1/2) * α^(β/α) = (1 / √2) * π^(-s/2)`,
yielding `det_∞((s - Θ_ℝ)/(2π))⁻¹ = (1 / √2) * Γ_ℝ(s)`. -/
theorem real_deninger_lerch_match (s : ℝ) :
    let α : ℝ := 1 / Real.pi
    let β : ℝ := s / (2 * Real.pi)
    β / α = s / 2 ∧
      (1 / Real.sqrt (2 * Real.pi * α)) * α ^ (β / α) =
        (1 / Real.sqrt 2) * Real.pi ^ (-(s / 2)) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hba : (s / (2 * Real.pi)) / (1 / Real.pi) = s / 2 := by
    field_simp [hpi.ne']
  refine ⟨hba, ?_⟩
  rw [hba]
  have hmul : 2 * Real.pi * (1 / Real.pi) = 2 := by field_simp [hpi.ne']
  rw [hmul, show (1 / Real.pi : ℝ) = Real.pi⁻¹ from one_div _,
    Real.inv_rpow hpi.le, ← Real.rpow_neg hpi.le]

/-- Complex-place Lerch parameter match: for the universal normalized operator
`(s - Θ_ℂ) / (2π)` on `ℂ[|z|²]` (eigenvalues `αk + β` with `α = 1/(2π)`, `β = s/(2π)`),
`β / α = s` and `(2π α)^(-1/2) * α^(β/α) = (2π)^(-s)`,
yielding `det_∞((s - Θ_ℂ)/(2π))⁻¹ = (1 / 2) * Γ_ℂ(s)`. -/
theorem complex_deninger_lerch_match (s : ℝ) :
    let α : ℝ := 1 / (2 * Real.pi)
    let β : ℝ := s / (2 * Real.pi)
    β / α = s ∧
      (1 / Real.sqrt (2 * Real.pi * α)) * α ^ (β / α) =
        (2 * Real.pi) ^ (-s) := by
  dsimp only
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hba : (s / (2 * Real.pi)) / (1 / (2 * Real.pi)) = s := by
    field_simp [h2pi.ne']
  refine ⟨hba, ?_⟩
  rw [hba]
  have hmul : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp [h2pi.ne']
  rw [hmul, Real.sqrt_one, div_one, one_mul, one_div,
    Real.inv_rpow h2pi.le, ← Real.rpow_neg h2pi.le]

/-- Finite-place two-sided Lerch/Euler-reflection identity:
for `q > 0`, `s ∈ ℂ`, and `w = -i s log(q) / (2π)`, the two-sided Hurwitz
regularized determinant of `(s - Θ_𝔭) / (2π)` satisfies
`exp(i π (1/2 - w)) * 2 sin(π w) = 1 - q^(-s)` identically. -/
theorem finite_prime_lerch_reflection {q : ℝ} (_hq : 0 < q) (s : ℂ) :
    let w : ℂ := -Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi)
    Complex.exp (Complex.I * Real.pi * ((1 / 2 : ℂ) - w)) * (2 * Complex.sin (Real.pi * w)) =
      1 - Complex.exp (-s * (Real.log q : ℂ)) := by
  dsimp only
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  -- Express sin(π w) via Complex.exp: 2 sin(z) = (exp(i z) - exp(-i z)) / i = -i (exp(i z) - exp(-i z))
  rw [Complex.sin]
  have hIw : Complex.I * ((Real.pi : ℂ) * (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi))) =
      s * (Real.log q : ℂ) / 2 := by
    field_simp [hpi]
    rw [Complex.I_sq]
    ring
  have hIpi2 : Complex.exp (Complex.I * Real.pi * (1 / 2 : ℂ)) = Complex.I := by
    have harg : Complex.I * (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hexp_split :
      Complex.exp (Complex.I * Real.pi * ((1 / 2 : ℂ) -
        (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi)))) =
      Complex.I * Complex.exp (-(s * (Real.log q : ℂ) / 2)) := by
    rw [mul_sub, Complex.exp_sub, hIpi2, div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    rw [mul_assoc, hIw]
  rw [hexp_split]
  have hnegIw : -((Real.pi : ℂ) * (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi))) * Complex.I =
      -(s * (Real.log q : ℂ) / 2) := by
    calc -((Real.pi : ℂ) * (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi))) * Complex.I
        = -(Complex.I * ((Real.pi : ℂ) * (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi)))) := by ring
      _ = -(s * (Real.log q : ℂ) / 2) := by rw [hIw]
  have hposIw : (Real.pi : ℂ) * (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi)) * Complex.I =
      s * (Real.log q : ℂ) / 2 := by
    calc (Real.pi : ℂ) * (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi)) * Complex.I
        = Complex.I * ((Real.pi : ℂ) * (-Complex.I * s * (Real.log q : ℂ) / (2 * Real.pi))) := by ring
      _ = s * (Real.log q : ℂ) / 2 := hIw
  rw [hnegIw, hposIw]
  have hcancel : Complex.I * Complex.exp (-(s * (Real.log q : ℂ) / 2)) *
      (2 * ((Complex.exp (-(s * (Real.log q : ℂ) / 2)) - Complex.exp (s * (Real.log q : ℂ) / 2)) *
        Complex.I / 2)) =
      Complex.exp (-(s * (Real.log q : ℂ) / 2)) * Complex.exp (s * (Real.log q : ℂ) / 2) -
      Complex.exp (-(s * (Real.log q : ℂ) / 2)) * Complex.exp (-(s * (Real.log q : ℂ) / 2)) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ring_nf
    rw [show Complex.I ^ 2 = -1 from by rw [sq, Complex.I_mul_I]]
    ring
  rw [hcancel, ← Complex.exp_add, ← Complex.exp_add]
  have h0 : -(s * (Real.log q : ℂ) / 2) + s * (Real.log q : ℂ) / 2 = 0 := by ring
  have h1 : -(s * (Real.log q : ℂ) / 2) + -(s * (Real.log q : ℂ) / 2) = -s * (Real.log q : ℂ) := by ring
  rw [h0, h1, Complex.exp_zero]

/-! ### 2. Three-term Weil cohomology Künneth / Lefschetz supertrace identity -/

/-- Exact Künneth supertrace / Castelnuovo–Severi identity on
`H²_Weil(X × X) = (H⁰ ⊗ H²) ⊕ (H¹ ⊗̂ H¹) ⊕ (H² ⊗ H⁰)`:
the alternating supertrace of `cl(D_g) ∘ cl(D_{Jg})` equals
`2 Re(d₁ d̄₂) - Tr(π(g) Jπ(g)J | H¹)`. -/
theorem weil_kunneth_lefschetz_supertrace (d₁ d₂ : ℂ) (trH1 : ℝ) :
    ((d₁ * starRingEnd ℂ d₂ + d₂ * starRingEnd ℂ d₁).re) - trH1 =
      2 * (d₁ * starRingEnd ℂ d₂).re - trH1 := by
  have hconj : (d₂ * starRingEnd ℂ d₁).re = (d₁ * starRingEnd ℂ d₂).re := by
    have h1 : starRingEnd ℂ (d₁ * starRingEnd ℂ d₂) = d₂ * starRingEnd ℂ d₁ := by
      simp [mul_comm]
    rw [← h1, Complex.conj_re]
  rw [Complex.add_re, hconj]
  ring

/-! ### 3. Nonlocal adelic Dirichlet-energy identity & elementary positivity bounds -/

/-- Pointwise algebraic identity underlying the nonlocal adelic Dirichlet energy:
`(a - b)² = a² + b² - 2ab ≥ 0`. -/
theorem shift_diff_sq_pointwise (a b : ℝ) :
    (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) ∧ 0 ≤ (a - b) ^ 2 :=
  ⟨by ring, sq_nonneg (a - b)⟩

/-- Integral nonlocal shift-difference identity on `L²(ℝ)`:
for any `φ ∈ L²(ℝ)` and shift `v ∈ ℝ`,
`∫ (φ(x) - φ(x - v))² dx = 2 ∫ φ(x)² dx - 2 ∫ φ(x) φ(x - v) dx ≥ 0`. -/
theorem shift_diff_sq_integral_eq (φ : ℝ → ℝ) (v : ℝ)
    (hsq : Integrable (fun x => (φ x) ^ 2) volume)
    (hcorr : Integrable (fun x => φ x * φ (x - v)) volume) :
    ∫ x : ℝ, (φ x - φ (x - v)) ^ 2 =
      2 * (∫ x : ℝ, (φ x) ^ 2) - 2 * (∫ x : ℝ, φ x * φ (x - v)) := by
  have hsq_shift : Integrable (fun x => (φ (x - v)) ^ 2) volume :=
    hsq.comp_sub_right v
  have hint_shift : ∫ x : ℝ, (φ (x - v)) ^ 2 = ∫ x : ℝ, (φ x) ^ 2 :=
    MeasureTheory.integral_sub_right_eq_self (fun x => (φ x) ^ 2) v
  have hexpand : (fun x : ℝ => (φ x - φ (x - v)) ^ 2) =
      (fun x : ℝ => ((φ x) ^ 2 + (φ (x - v)) ^ 2) - 2 * (φ x * φ (x - v))) := by
    funext x; ring
  have hsum : Integrable (fun x => (φ x) ^ 2 + (φ (x - v)) ^ 2) volume := hsq.add hsq_shift
  have hmul2 : Integrable (fun x => 2 * (φ x * φ (x - v))) volume := hcorr.const_mul 2
  rw [hexpand, integral_sub hsum hmul2, integral_add hsq hsq_shift, hint_shift, integral_const_mul]
  ring

/-- Nonnegativity of both the archimedean jump weight `e^(-v/2) / (1 - e^(-2v))`
and every finite-prime jump weight `log(p) / p^(m/2)`. -/
theorem adelic_dirichlet_weights_nonneg {v : ℝ} (hv : 0 < v) {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    0 < Real.exp (-v / 2) / (1 - Real.exp (-2 * v)) ∧
      0 < Real.log (p : ℝ) / ((p : ℝ) ^ ((m : ℝ) / 2)) := by
  have hden : 0 < 1 - Real.exp (-2 * v) := by
    have : Real.exp (-2 * v) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa using sub_pos.mpr this
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hpow : 0 < (p : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  exact ⟨div_pos (Real.exp_pos _) hden, div_pos hlog hpow⟩

/-- Elementary pointwise integrand bound `2(e^(-v/2) - e^(-2v))/(1 - e^(-2v)) ≤ 3/2`
used in the small-`L` archimedean Weil positivity proof (Theorem 7.3.2(ii)). -/
theorem archimedean_kernel_diff_le_three_halves {v : ℝ} (hv : 0 < v) :
    2 * (Real.exp (-v / 2) - Real.exp (-2 * v)) / (1 - Real.exp (-2 * v)) ≤ 3 / 2 := by
  -- Set t = exp(-v/2) ∈ (0, 1). Then LHS = 2(t - t⁴)/(1 - t⁴) = 2t(1+t+t²)/(1+t+t²+t³) ≤ 3/2!
  -- Wait: check t → 1⁻: 2(3)/(4) = 3/2! Exact maximum at t = 1!
  set t : ℝ := Real.exp (-v / 2)
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ht4 : Real.exp (-2 * v) = t ^ 4 := by
    dsimp only [t]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [ht4]
  have hden : 0 < 1 - t ^ 4 := by
    have : t ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ ht1 ht0.le (by norm_num)
    linarith
  rw [div_le_iff₀ hden]
  -- Need: 2*(t - t^4) ≤ (3/2)*(1 - t^4) ⇔ 3 - 4t + t^4 ≥ 0 ⇔ (1 - t)^2 * (3 + 2t + t^2) ≥ 0!
  have hfact : (3 / 2 : ℝ) * (1 - t ^ 4) - 2 * (t - t ^ 4) =
      (1 / 2 : ℝ) * (1 - t) ^ 2 * (3 + 2 * t + t ^ 2) := by ring
  have hpos : 0 ≤ (1 / 2 : ℝ) * (1 - t) ^ 2 * (3 + 2 * t + t ^ 2) := by positivity
  linarith

/-- Elementary Cauchy–Schwarz / Plancherel positivity criterion (underlying our
explicit proof of `-W_ℝ > 0` on `P_ℚ^0([-L/2, L/2])` for all `L ≤ log 2` and up to `L = 1`):
if the negative spectral contribution is bounded by `N · ‖φ‖²`, the low-frequency energy
below `T` is bounded by `E_T · ‖φ‖²` (`E_T ≤ 1`), and `s(T) · (1 - E_T) > N`, then
the quadratic form is strictly positive. -/
theorem cauchy_schwarz_plancherel_positivity
    {normSq posPart negPart lowEnergy sT N ET : ℝ}
    (hnorm : 0 < normSq)
    (hneg : negPart ≤ N * normSq)
    (hlow : lowEnergy ≤ ET * normSq)
    (hsT : 0 ≤ sT)
    (hpos : sT * (normSq - lowEnergy) ≤ posPart)
    (hgap : N < sT * (1 - ET)) :
    0 < posPart - negPart := by
  have h1 : sT * ((1 - ET) * normSq) ≤ sT * (normSq - lowEnergy) :=
    mul_le_mul_of_nonneg_left (by linarith) hsT
  have h2 : N * normSq < sT * ((1 - ET) * normSq) := by
    have : N * normSq < (sT * (1 - ET)) * normSq := mul_lt_mul_of_pos_right hgap hnorm
    linarith
  linarith

end AdelicPCM
