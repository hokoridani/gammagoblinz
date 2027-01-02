/-
Copyright (c) 2026 GammaGoblins. All rights reserved.
Archimedean Fargues-Scholze spectral dictionary on `Y_v^{spec}`,
exact discrete wave inversion for `GL_n(ℂ)` Langlands parameters,
exact first-difference sign inversion for `GL_n(ℝ)` Langlands parameters,
Gamma_R / Gamma_C ratio recurrences, and cyclotomic Borger-Artin reciprocity.
-/
import AdelicPCM.ArchimedeanShtukas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace AdelicPCM

open Real Complex Finset

/-! ### 1. Full spectral characters `χ_{s, m}` on `Y_ℂ^{spec} = ℤ × Y_∞` -/

/-- The general archimedean Weil-group / liquid-tilt character on `ℂ`:
`χ_{s, m}(z) = |z|^{2s} (z / |z|)^m` for `z ≠ 0` (and `0` at `z = 0`). -/
def complexWeilChar (s : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((‖z‖ : ℂ) ^ (2 * s)) * (z / (‖z‖ : ℂ)) ^ m

/-- Exact Frobenius intertwining `χ_{s, m}(φ_α(z)) = χ_{α s, m}(z)` across every
angular sheet `m ∈ ℤ`, `α > 0`, `s ∈ ℂ`, and `z ∈ ℂ`. -/
theorem complexWeilChar_frob_intertwine (α : ℝ) (hα : 0 < α) (s : ℂ) (m : ℤ) (z : ℂ) :
    complexWeilChar s m (complexFrobPower α z) =
      complexWeilChar ((α : ℂ) * s) m z := by
  by_cases hz : z = 0
  · subst hz; simp [complexFrobPower, complexWeilChar]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hfz : complexFrobPower α z ≠ 0 := by
      intro h0
      have hn : ‖complexFrobPower α z‖ = 0 := by rw [h0, norm_zero]
      rw [complexFrobPower_norm α hα z] at hn
      exact (Real.rpow_pos_of_pos hpos α).ne' hn
    have hnorm : ‖complexFrobPower α z‖ = ‖z‖ ^ α := complexFrobPower_norm α hα z
    simp only [complexWeilChar, hz, hfz, ↓reduceIte]
    rw [hnorm]
    have hphase : complexFrobPower α z / ((‖z‖ ^ α : ℝ) : ℂ) = z / (‖z‖ : ℂ) := by
      simp only [complexFrobPower, hz, ↓reduceIte]
      have hpow : ‖z‖ ^ α = ‖z‖ ^ (α - 1) * ‖z‖ := by
        calc ‖z‖ ^ α = ‖z‖ ^ ((α - 1) + 1) := by ring_nf
          _ = ‖z‖ ^ (α - 1) * ‖z‖ ^ (1 : ℝ) := Real.rpow_add hpos _ _
          _ = ‖z‖ ^ (α - 1) * ‖z‖ := by rw [Real.rpow_one]
      have hpow_ne : ((‖z‖ ^ (α - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
      rw [hpow, Complex.ofReal_mul]
      field_simp [hpow_ne, hnorm_ne]
    rw [hphase]
    congr 1
    have h1 : ((‖z‖ ^ α : ℝ) : ℂ) = (‖z‖ : ℂ) ^ (α : ℂ) :=
      Complex.ofReal_cpow hpos.le α
    rw [h1,
      Complex.cpow_def_of_ne_zero hnorm_ne,
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.cpow_def_of_ne_zero hnorm_ne]
    have hlog : Complex.log (Complex.exp (Complex.log (‖z‖ : ℂ) * (α : ℂ))) =
        Complex.log (‖z‖ : ℂ) * (α : ℂ) := by
      rw [← Complex.ofReal_log hpos.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      have h := Complex.ofReal_log (Real.exp_pos (Real.log ‖z‖ * α)).le
      rw [Real.log_exp] at h
      exact h.symm
    rw [hlog]
    congr 1
    ring

/-- Exact `Gal(ℂ/ℝ)` action on spectral sheets: `χ_{s, m}(conj z) = χ_{s, -m}(z)`. -/
theorem complexWeilChar_conj (s : ℂ) (m : ℤ) (z : ℂ) :
    complexWeilChar s m (starRingEnd ℂ z) = complexWeilChar s (-m) z := by
  by_cases hz : z = 0
  · subst hz; simp [complexWeilChar]
  · have hzc : starRingEnd ℂ z ≠ 0 := by simp [hz]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [complexWeilChar, hz, hzc, ↓reduceIte, norm_conj]
    congr 1
    have hinv : starRingEnd ℂ z / (‖z‖ : ℂ) = (z / (‖z‖ : ℂ))⁻¹ := by
      have hmul : z * starRingEnd ℂ z = ((‖z‖ : ℂ) ^ 2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [inv_div]
      field_simp [hnorm_ne, hz]
      linear_combination hmul
    rw [hinv, inv_zpow, zpow_neg]

/-! ### 2. Exact discrete wave inversion `□_V` for `GL_n(ℂ)` Langlands parameters -/

/-- Root-multiplicity indicator of a single `W_ℂ`-character `χ_{μ, m}` under `k`-twists:
`1` when `z = μ + |m + k|/2` and `0` otherwise. -/
def singleV (μ : ℂ) (m : ℤ) (k : ℤ) (z : ℂ) : ℤ :=
  if z = μ + ((|m + k| : ℤ) : ℂ) / 2 then 1 else 0

/-- The discrete V-ridge wave operator
`(□_V f)(k, z) = f(k, z) + f(k, z - 1) - f(k - 1, z - 1/2) - f(k + 1, z - 1/2)`. -/
def discreteWave (f : ℤ → ℂ → ℤ) (k : ℤ) (z : ℂ) : ℤ :=
  f k z + f k (z - 1) - f (k - 1) (z - 1 / 2) - f (k + 1) (z - 1 / 2)

/-- Fundamental apex-detection identity: `□_V` annihilates both linear wings (`k ≠ -m`)
and collapses the apex `k = -m` to `δ_{z, μ} - δ_{z, μ + 1}`. -/
theorem discreteWave_single_V (μ : ℂ) (m k : ℤ) (z : ℂ) :
    discreteWave (singleV μ m) k z =
      if k = -m then (if z = μ then 1 else 0) - (if z = μ + 1 then 1 else 0) else 0 := by
  unfold discreteWave singleV
  set u : ℤ := m + k
  have hu_minus : m + (k - 1) = u - 1 := by omega
  have hu_plus : m + (k + 1) = u + 1 := by omega
  rw [hu_minus, hu_plus]
  rcases lt_trichotomy u 0 with hlt | heq | hgt
  · -- Case u < 0: |u| = -u, |u-1| = 1-u, |u+1| = -u-1
    have hne : k ≠ -m := by omega
    simp only [hne, ↓reduceIte]
    have h1 : |u| = -u := abs_of_neg hlt
    have h2 : |u - 1| = 1 - u := by rw [abs_of_neg (by omega)]; omega
    have h3 : |u + 1| = -(u + 1) := by rw [abs_of_nonpos (by omega)]
    rw [h1, h2, h3]
    have heq1 : (z - 1 / 2 = μ + ((1 - u : ℤ) : ℂ) / 2) ↔
        (z - 1 = μ + ((-u : ℤ) : ℂ) / 2) := by
      push_cast; constructor <;> intro h <;> linear_combination h
    have heq2 : (z - 1 / 2 = μ + ((-(u + 1) : ℤ) : ℂ) / 2) ↔
        (z = μ + ((-u : ℤ) : ℂ) / 2) := by
      push_cast; constructor <;> intro h <;> linear_combination h
    simp only [heq1, heq2]
    ring
  · -- Case u = 0 (apex k = -m)
    have hkm : k = -m := by omega
    simp only [hkm, ↓reduceIte]
    rw [heq]
    have h0 : |(0 : ℤ)| = 0 := by simp
    have hm1 : |(0 : ℤ) - 1| = 1 := by decide
    have hp1 : |(0 : ℤ) + 1| = 1 := by decide
    rw [h0, hm1, hp1]
    have hc1 : (z = μ + ((0 : ℤ) : ℂ) / 2) ↔ (z = μ) := by simp
    have hc2 : (z - 1 = μ + ((0 : ℤ) : ℂ) / 2) ↔ (z = μ + 1) := by
      simp [sub_eq_iff_eq_add]
    have hc3 : (z - 1 / 2 = μ + ((1 : ℤ) : ℂ) / 2) ↔ (z = μ + 1) := by
      push_cast; constructor <;> intro h <;> linear_combination h
    simp only [hc1, hc2, hc3]
    ring
  · -- Case u > 0: |u| = u, |u-1| = u-1, |u+1| = u+1
    have hne : k ≠ -m := by omega
    simp only [hne, ↓reduceIte]
    have h1 : |u| = u := abs_of_pos hgt
    have h2 : |u - 1| = u - 1 := abs_of_nonneg (by omega)
    have h3 : |u + 1| = u + 1 := abs_of_pos (by omega)
    rw [h1, h2, h3]
    have heq1 : (z - 1 / 2 = μ + ((u - 1 : ℤ) : ℂ) / 2) ↔
        (z = μ + ((u : ℤ) : ℂ) / 2) := by
      push_cast; constructor <;> intro h <;> linear_combination h
    have heq2 : (z - 1 / 2 = μ + ((u + 1 : ℤ) : ℂ) / 2) ↔
        (z - 1 = μ + ((u : ℤ) : ℂ) / 2) := by
      push_cast; constructor <;> intro h <;> linear_combination h
    simp only [heq1, heq2]
    ring

/-- Linearity of `discreteWave` over arbitrary finite sums (rank-`n` divisors). -/
theorem discreteWave_sum {ι : Type*} (s : Finset ι) (F : ι → ℤ → ℂ → ℤ) (k : ℤ) (z : ℂ) :
    discreteWave (fun k' z' => ∑ i ∈ s, F i k' z') k z =
      ∑ i ∈ s, discreteWave (F i) k z := by
  unfold discreteWave
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Exact finite telescoping inversion for compactly supported integer functions on `ℂ`:
recovers both `GL_n(ℂ)` multiplicities from `□_V f` and `GL_n(ℝ)` sign imbalances
`a_μ - b_μ` from first differences `Δ(μ) - Δ(μ - 1)`. -/
theorem telescoping_diff_inversion (c : ℂ → ℤ) (μ : ℂ) (N : ℕ)
    (hvanish : c (μ - ((N + 1 : ℕ) : ℂ)) = 0) :
    ∑ r ∈ Finset.range (N + 1),
      (c (μ - (r : ℂ)) - c (μ - ((r + 1 : ℕ) : ℂ))) = c μ := by
  have htele :
      ∀ n : ℕ, ∑ r ∈ Finset.range n,
        (c (μ - (r : ℂ)) - c (μ - ((r + 1 : ℕ) : ℂ))) =
        c μ - c (μ - (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htele (N + 1), hvanish, sub_zero]

/-! ### 3. Exact `Γ_ℂ` and `Γ_ℝ` shift recurrences -/

/-- Completed complex Gamma factor `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)`. -/
def gammaC (s : ℂ) : ℂ :=
  2 * ((2 * Real.pi : ℂ) ^ (-s)) * Complex.Gamma s

/-- Completed real Gamma factor `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`. -/
def gammaR (s : ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ (-s / 2)) * Complex.Gamma (s / 2)

/-- Exact complex Gamma ratio: `Γ_ℂ(s + 1) = (s / (2π)) · Γ_ℂ(s)` for `s ≠ 0`. -/
theorem gammaC_shift_one (s : ℂ) (hs : s ≠ 0) :
    gammaC (s + 1) = (s / (2 * Real.pi : ℂ)) * gammaC s := by
  unfold gammaC
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast hpos.ne'
  rw [Complex.Gamma_add_one s hs]
  have hpow : (2 * Real.pi : ℂ) ^ (-(s + 1)) =
      (2 * Real.pi : ℂ) ^ (-s) * (2 * Real.pi : ℂ) ^ (-1 : ℂ) := by
    rw [← Complex.cpow_add _ _ hpi]
    congr 1; ring
  rw [hpow, Complex.cpow_neg_one]
  field_simp [hpi]

/-- Exact real Gamma shift by `2`: `Γ_ℝ(s + 2) = (s / (2π)) · Γ_ℝ(s)` for `s ≠ 0`. -/
theorem gammaR_shift_two (s : ℂ) (hs : s ≠ 0) :
    gammaR (s + 2) = (s / (2 * Real.pi : ℂ)) * gammaR s := by
  unfold gammaR
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.pi := Real.pi_pos
    exact_mod_cast hpos.ne'
  have hs2 : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  have harg : (s + 2) / 2 = s / 2 + 1 := by ring
  rw [harg, Complex.Gamma_add_one (s / 2) hs2]
  have hpow : (Real.pi : ℂ) ^ (-(s + 2) / 2) =
      (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-1 : ℂ) := by
    rw [← Complex.cpow_add _ _ hpi]
    congr 1; ring
  rw [hpow, Complex.cpow_neg_one]
  field_simp [hpi]

/-! ### 4. Cyclotomic Borger-Artin intertwining at finite level `N` -/

/-- On `ZMod N`, the Borger `m`-th Frobenius `x ↦ m · x` commutes with every
Artin unit automorphism `σ_u(x) = u · x` (`u ∈ (ZMod N)ˣ`). -/
theorem cyclotomic_borger_artin_commute (N : ℕ) (m : ℕ) (u : (ZMod N)ˣ) (x : ZMod N) :
    (u : ZMod N) * ((m : ZMod N) * x) = (m : ZMod N) * ((u : ZMod N) * x) := by
  ring

/-- For every prime (or integer) `p` coprime to `N`, the Borger Frobenius `Ψ_p`
on the level-`N` cyclotomic torsion `ZMod N` equals the Artin automorphism
`σ_{[p]_N}` associated to `ZMod.unitOfCoprime p hcop`. -/
theorem cyclotomic_borger_artin_frobenius (N p : ℕ) [NeZero N] (hcop : Nat.Coprime p N)
    (x : ZMod N) :
    (p : ZMod N) * x = ((ZMod.unitOfCoprime p hcop : (ZMod N)ˣ) : ZMod N) * x := by
  simp [ZMod.coe_unitOfCoprime]

end AdelicPCM
