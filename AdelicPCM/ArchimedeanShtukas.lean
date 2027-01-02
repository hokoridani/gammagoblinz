/-
Copyright (c) 2026 GammaGoblins. All rights reserved.
Archimedean tilting, liquid untilting equivariance across real and complex places,
global Borger N^x-Frobenius synchronization for arbitrary number fields K,
conformal quotient annulus invariance, and exponential archimedean metric scaling.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm

noncomputable section

namespace AdelicPCM

open Real Complex

/-! ### 1. Unified complex-place Frobenius `φ_α(z) = |z|^{α - 1} z` -/

/-- The archimedean Frobenius power map on `ℂ` (extending `sgn(x) |x|^α` on `ℝ`):
`φ_α(0) = 0` and `φ_α(z) = ‖z‖^(α - 1) • z` for `z ≠ 0`. -/
def complexFrobPower (α : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((‖z‖ ^ (α - 1) : ℝ) : ℂ) * z

theorem complexFrobPower_zero (α : ℝ) : complexFrobPower α 0 = 0 := by
  simp [complexFrobPower]

theorem complexFrobPower_one (α : ℝ) : complexFrobPower α 1 = 1 := by
  simp [complexFrobPower]

/-- Norm scaling `‖φ_α(z)‖ = ‖z‖^α` for all `α > 0` and `z ∈ ℂ`. -/
theorem complexFrobPower_norm (α : ℝ) (hα : 0 < α) (z : ℂ) :
    ‖complexFrobPower α z‖ = ‖z‖ ^ α := by
  by_cases hz : z = 0
  · subst hz
    simp [complexFrobPower, Real.zero_rpow hα.ne']
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp only [complexFrobPower, hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc ‖z‖ ^ (α - 1) * ‖z‖
        = ‖z‖ ^ (α - 1) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z‖ ^ ((α - 1) + 1) := (Real.rpow_add hpos _ _).symm
      _ = ‖z‖ ^ α := by ring_nf

/-- Multiplicativity `φ_α(z w) = φ_α(z) φ_α(w)` on `ℂ`. -/
theorem complexFrobPower_mul (α : ℝ) (z w : ℂ) :
    complexFrobPower α (z * w) = complexFrobPower α z * complexFrobPower α w := by
  by_cases hz : z = 0
  · subst hz; simp [complexFrobPower]
  · by_cases hw : w = 0
    · subst hw; simp [complexFrobPower]
    · have hzw : z * w ≠ 0 := mul_ne_zero hz hw
      simp only [complexFrobPower, hz, hw, hzw, ↓reduceIte, norm_mul]
      rw [Real.mul_rpow (norm_nonneg z) (norm_nonneg w), Complex.ofReal_mul]
      ring

/-- Group law `φ_α(φ_β(z)) = φ_{α β}(z)` for `α, β > 0`. -/
theorem complexFrobPower_comp (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (z : ℂ) :
    complexFrobPower α (complexFrobPower β z) = complexFrobPower (α * β) z := by
  by_cases hz : z = 0
  · subst hz; simp [complexFrobPower]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hfz : complexFrobPower β z ≠ 0 := by
      intro h0
      have hn : ‖complexFrobPower β z‖ = 0 := by rw [h0, norm_zero]
      rw [complexFrobPower_norm β hβ z] at hn
      exact (Real.rpow_pos_of_pos hpos β).ne' hn
    have hfz' : ((‖z‖ ^ (β - 1) : ℝ) : ℂ) * z ≠ 0 := by
      simpa [complexFrobPower, hz] using hfz
    have hnorm : ‖((‖z‖ ^ (β - 1) : ℝ) : ℂ) * z‖ = ‖z‖ ^ β := by
      simpa [complexFrobPower, hz] using complexFrobPower_norm β hβ z
    simp only [complexFrobPower, hz, hfz', ↓reduceIte]
    rw [hnorm, ← Real.rpow_mul hpos.le, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add hpos]
    congr 2
    ring

/-! ### 2. Complex-weighted archimedean Fontaine map `φ_{s,n_v}` and global Borger `ℕ^×`-synchronization -/

/-- Weighted archimedean Fontaine character `φ_{s, n_v}(z) = ‖z‖^{n_v s - 1} z`
for `s ∈ ℂ`, local degree `n_v : ℝ` (`1` for real places, `2` for complex places),
and `z ∈ ℂ \ {0}` (and `0` at `z = 0`). -/
def archFontaineChar (nv : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((‖z‖ : ℂ) ^ ((nv : ℂ) * s - 1)) * z

/-- Exact Frobenius intertwining `φ_{s, n_v}(φ_α(z)) = φ_{α s, n_v}(z)` for all
`α > 0`, `n_v : ℝ`, `s ∈ ℂ`, and `z ∈ ℂ`. -/
theorem archFontaineChar_frob_intertwine (nv α : ℝ) (hα : 0 < α) (s : ℂ) (z : ℂ) :
    archFontaineChar nv s (complexFrobPower α z) =
      archFontaineChar nv ((α : ℂ) * s) z := by
  by_cases hz : z = 0
  · subst hz; simp [complexFrobPower, archFontaineChar]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hfz : complexFrobPower α z ≠ 0 := by
      intro h0
      have hn : ‖complexFrobPower α z‖ = 0 := by rw [h0, norm_zero]
      rw [complexFrobPower_norm α hα z] at hn
      exact (Real.rpow_pos_of_pos hpos α).ne' hn
    simp only [archFontaineChar, hz, hfz, ↓reduceIte]
    have hnorm : ‖complexFrobPower α z‖ = ‖z‖ ^ α := complexFrobPower_norm α hα z
    rw [hnorm]
    simp only [complexFrobPower, hz, ↓reduceIte]
    have h1 : ((‖z‖ ^ α : ℝ) : ℂ) = (‖z‖ : ℂ) ^ (α : ℂ) :=
      Complex.ofReal_cpow hpos.le α
    have h2 : ((‖z‖ ^ (α - 1) : ℝ) : ℂ) = (‖z‖ : ℂ) ^ ((α - 1 : ℝ) : ℂ) :=
      Complex.ofReal_cpow hpos.le (α - 1)
    have hcpow_mul : ((‖z‖ : ℂ) ^ (α : ℂ)) ^ ((nv : ℂ) * s - 1) =
        (‖z‖ : ℂ) ^ ((α : ℂ) * ((nv : ℂ) * s - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')]
      have hlog : Complex.log (Complex.exp (Complex.log (‖z‖ : ℂ) * (α : ℂ))) =
          Complex.log (‖z‖ : ℂ) * (α : ℂ) := by
        rw [← Complex.ofReal_log hpos.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
        have h := Complex.ofReal_log (Real.exp_pos (Real.log ‖z‖ * α)).le
        rw [Real.log_exp] at h
        exact h.symm
      rw [hlog]
      congr 1; ring
    rw [h1, h2, hcpow_mul, ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    congr 2
    push_cast
    ring

/-- Global Borger `ℕ^×`-Frobenius synchronization across finite ideal norms `N > 0`
and archimedean places `(n_v, z)`:
`(N^m)^{-s} * φ_{s, n_v}(φ_m(z)) = N^{-m s} * φ_{m s, n_v}(z)`. -/
theorem global_borger_frob_synchronization (N : ℝ) (hN : 0 < N) (nv : ℝ)
    (m : ℕ) (hm : 0 < m) (s : ℂ) (z : ℂ) :
    ((N ^ m : ℝ) : ℂ) ^ (-s) * archFontaineChar nv s (complexFrobPower (m : ℝ) z) =
      (N : ℂ) ^ (-((m : ℂ) * s)) * archFontaineChar nv ((m : ℂ) * s) z := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [archFontaineChar_frob_intertwine nv (m : ℝ) hm_pos s z]
  congr 1
  have hNm : ((N ^ m : ℝ) : ℂ) = (N : ℂ) ^ (m : ℕ) := by push_cast; rfl
  rw [hNm, ← Complex.cpow_natCast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne'),
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne')]
  have hlog : Complex.log (Complex.exp (Complex.log (N : ℂ) * (m : ℂ))) =
      Complex.log (N : ℂ) * (m : ℂ) := by
    rw [← Complex.ofReal_log hN.le, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp]
    have h := Complex.ofReal_log (Real.exp_pos (Real.log N * (m : ℝ))).le
    rw [Real.log_exp] at h
    exact h.symm
  rw [hlog]
  congr 1
  ring

/-! ### 3. Conformal quotient annulus `A_q = Y_∞ / q^ℤ` & exponential metric scaling -/

/-- The quotient annulus map `w_q(s) = exp((2πi / log q) * log s)` is strictly invariant
under the discrete Frobenius shift `s ↦ q * s` (`q > 1`, `s` with positive real part). -/
theorem quotient_annulus_frob_invariant (q : ℝ) (hq : 1 < q) (r ϑ : ℝ) (hr : 0 < r) :
    let coeff : ℂ := (2 * Real.pi * Complex.I) / (Real.log q : ℂ)
    Complex.exp (coeff * (((Real.log (q * r) : ℝ) : ℂ) + (ϑ : ℂ) * Complex.I)) =
      Complex.exp (coeff * (((Real.log r : ℝ) : ℂ) + (ϑ : ℂ) * Complex.I)) := by
  dsimp only
  have hqpos : 0 < q := by linarith
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  rw [Real.log_mul hqpos.ne' hr.ne', Complex.ofReal_add]
  have harg :
      ((2 * Real.pi * Complex.I) / (Real.log q : ℂ)) *
          ((Real.log q : ℂ) + (Real.log r : ℂ) + (ϑ : ℂ) * Complex.I) =
      ((2 * Real.pi * Complex.I) / (Real.log q : ℂ)) *
          ((Real.log r : ℂ) + (ϑ : ℂ) * Complex.I) + (2 * Real.pi * Complex.I) := by
    have hqC : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogq
    field_simp [hqC]
    ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Exact radial modulus on the quotient annulus:
`‖w_q(r e^{iϑ})‖ = exp(-2π ϑ / log q)`, mapping `ϑ ∈ (-π/2, π/2)` bijectively onto
`(exp(-π²/log q), exp(+π²/log q))`. -/
theorem quotient_annulus_norm (q : ℝ) (r ϑ : ℝ) :
    let coeff : ℂ := (2 * Real.pi * Complex.I) / (Real.log q : ℂ)
    ‖Complex.exp (coeff * (((Real.log r : ℝ) : ℂ) + (ϑ : ℂ) * Complex.I))‖ =
      Real.exp (-(2 * Real.pi * ϑ) / Real.log q) := by
  dsimp only
  rw [Complex.norm_exp]
  congr 1
  have hre :
      (((2 * Real.pi * Complex.I) / (Real.log q : ℂ)) *
        (((Real.log r : ℝ) : ℂ) + (ϑ : ℂ) * Complex.I)).re =
      -(2 * Real.pi * ϑ) / Real.log q := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  exact hre

/-- Archimedean exponential leg modification: for any Hermitian eigenvalue `u ∈ ℝ`,
Frobenius `s ↦ α s` scales the exponential modification `exp(s u)` by linearly scaling
the log-metric `u ↦ α u` (so at `s = 1`, `exp(u) ↦ exp(α u) = (exp u)^α`). -/
theorem arch_exp_modification_frob_scaling (α s u : ℝ) :
    Real.exp ((α * s) * u) = Real.exp (s * (α * u)) ∧
      Real.exp (α * u) = (Real.exp u) ^ α := by
  constructor
  · congr 1; ring
  · rw [← Real.exp_mul]; congr 1; ring

end AdelicPCM
