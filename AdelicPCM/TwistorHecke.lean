/-
Copyright (c) 2026 GammaGoblins. All rights reserved.
Algebraic core of Section 7:
  1. S^1-eigenjet degree identity a + b = |m| + 2 * min(a, b) explaining the |m|/2 V-ridge.
  2. Quotient annulus Laurent Frobenius eigenvalue w_q(alpha * s)^n = alpha^{2pi i n / log q} w_q(s)^n.
  3. Cayley isomorphism Y_infty <-> open unit disk, twistor involution tau(s) = -1/conj(s),
     fixed-point-freeness, and Frobenius inversion tau(Phi_alpha(s)) = Phi_{alpha^{-1}}(tau(s)).
  4. Quaternionic commutant End_tau(O(1/2)) = H inside M_2(C).
-/
import AdelicPCM.ArchimedeanLanglands
import Mathlib.Data.Matrix.Basic

noncomputable section

namespace AdelicPCM

open Real Complex

/-! ### 1. Exact `S^1`-eigenjet degree identity explaining the `|m|/2` V-ridge -/

/-- For every monomial `z^a z̄^b` (`a, b : ℕ`) of `S^1`-weight `m = a - b : ℤ`,
the total degree `a + b` equals `|m| + 2 * min(a, b)`, so `Θ_ℂ = -(a+b)/2` has
exact spectrum `{-(k + |m|/2) : k ∈ ℕ}` with minimum shift `|m|/2`. -/
theorem jet_total_degree_eq_abs_weight (a b : ℕ) (m : ℤ)
    (hm : (a : ℤ) - (b : ℤ) = m) :
    ((a + b : ℕ) : ℤ) = |m| + 2 * ((min a b : ℕ) : ℤ) := by
  by_cases h : a ≤ b
  · have hmin : min a b = a := Nat.min_eq_left h
    have hm_le : m ≤ 0 := by omega
    rw [hmin, abs_of_nonpos hm_le]
    omega
  · have hlt : b ≤ a := Nat.le_of_not_le h
    have hmin : min a b = b := Nat.min_eq_right hlt
    have hm_ge : 0 ≤ m := by omega
    rw [hmin, abs_of_nonneg hm_ge]
    omega

/-! ### 2. Quotient annulus Laurent Frobenius eigenvalue law -/

/-- On the quotient annulus `A_q = Y_∞ / q^ℤ`, scaling `r ↦ α r` (`α > 0`) multiplies
the `n`-th Laurent mode `w_q(r e^{iϑ})^n` by `exp((2πi n / log q) * log α)`. -/
theorem annulus_laurent_frob_eigenvalue (q α r ϑ : ℝ) (hq : 1 < q) (hα : 0 < α)
    (hr : 0 < r) (n : ℤ) :
    let coeff : ℂ := (2 * Real.pi * Complex.I) / (Real.log q : ℂ)
    let w : ℝ → ℂ := fun rho =>
      Complex.exp (coeff * (((Real.log rho : ℝ) : ℂ) + (ϑ : ℂ) * Complex.I))
    (w (α * r)) ^ n =
      Complex.exp (((n : ℂ) * coeff) * (Real.log α : ℂ)) * (w r) ^ n := by
  dsimp only
  rw [Real.log_mul hα.ne' hr.ne', Complex.ofReal_add]
  have hsplit :
      ((2 * Real.pi * Complex.I) / (Real.log q : ℂ)) *
          ((Real.log α : ℂ) + (Real.log r : ℂ) + (ϑ : ℂ) * Complex.I) =
      ((2 * Real.pi * Complex.I) / (Real.log q : ℂ)) * (Real.log α : ℂ) +
      ((2 * Real.pi * Complex.I) / (Real.log q : ℂ)) *
          ((Real.log r : ℂ) + (ϑ : ℂ) * Complex.I) := by
    ring
  rw [hsplit, Complex.exp_add, mul_zpow, ← Complex.exp_int_mul]
  congr 2
  ring

/-! ### 3. Cayley-twistor gluing `Y_∞ ↪ P^1_R^{tw}` -/

/-- The Cayley transform `C(s) = (s - 1) / (s + 1)` mapping `Y_∞ = {Re(s) > 0}` onto
the open unit disk `|z| < 1`. -/
def cayley (s : ℂ) : ℂ := (s - 1) / (s + 1)

/-- The inverse Cayley transform `C⁻¹(z) = (1 + z) / (1 - z)`. -/
def cayleyInv (z : ℂ) : ℂ := (1 + z) / (1 - z)

/-- The twistor anti-holomorphic involution `τ(s) = -1 / conj(s)` in the `s`-coordinate. -/
def twistorInvS (s : ℂ) : ℂ := -(1 : ℂ) / (starRingEnd ℂ s)

/-- `|C(s)| < 1 ↔ Re(s) > 0` for every `s ≠ -1`: the archimedean half-plane `Y_∞` is
literally the open upper hemisphere `|z| < 1` of the twistor projective line. -/
theorem cayley_norm_lt_one_iff_re_pos (s : ℂ) (hs : s + 1 ≠ 0) :
    ‖cayley s‖ < 1 ↔ 0 < s.re := by
  unfold cayley
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hs)]
  have hsq : ‖s - 1‖ < ‖s + 1‖ ↔ ‖s - 1‖ ^ 2 < ‖s + 1‖ ^ 2 := by
    constructor
    · intro h; nlinarith [norm_nonneg (s - 1)]
    · intro h; nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  rw [hsq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  constructor <;> intro h <;> linarith

/-- Under the Cayley map, the standard twistor involution `z ↦ -1 / conj(z)` pulls back
identically to `s ↦ -1 / conj(s)`. -/
theorem cayley_twistor_involution (s : ℂ) (hs0 : s ≠ 0) (hs1 : s - 1 ≠ 0) (hsm1 : s + 1 ≠ 0) :
    cayleyInv (-(1 : ℂ) / starRingEnd ℂ (cayley s)) = twistorInvS s := by
  unfold cayleyInv cayley twistorInvS
  have hc0 : starRingEnd ℂ s ≠ 0 := by simp [hs0]
  have hcm1 : starRingEnd ℂ s - 1 ≠ 0 := by
    intro h
    have h' : starRingEnd ℂ (s - 1) = 0 := by simpa using h
    have h'' := congr_arg (starRingEnd ℂ) h'
    exact hs1 (by simpa using h'')
  have hcp1 : starRingEnd ℂ s + 1 ≠ 0 := by
    intro h
    have h' : starRingEnd ℂ (s + 1) = 0 := by simpa using h
    have h'' := congr_arg (starRingEnd ℂ) h'
    exact hsm1 (by simpa using h'')
  rw [map_div₀, map_sub, map_add, map_one]
  have h1 : -(1 : ℂ) / ((starRingEnd ℂ s - 1) / (starRingEnd ℂ s + 1)) =
      -(starRingEnd ℂ s + 1) / (starRingEnd ℂ s - 1) := by
    field_simp [hcm1, hcp1]
  rw [h1]
  have hdenom : (1 : ℂ) - -(starRingEnd ℂ s + 1) / (starRingEnd ℂ s - 1) =
      (2 * starRingEnd ℂ s) / (starRingEnd ℂ s - 1) := by
    field_simp [hcm1]
    ring
  have hnum : (1 : ℂ) + -(starRingEnd ℂ s + 1) / (starRingEnd ℂ s - 1) =
      (-2 : ℂ) / (starRingEnd ℂ s - 1) := by
    field_simp [hcm1]
    ring
  rw [hnum, hdenom]
  field_simp [hcm1, hc0]

/-- The twistor involution has no finite fixed points (`-1 / conj(s) ≠ s` for all `s ≠ 0`). -/
theorem twistor_involution_no_fixed_points (s : ℂ) (hs : s ≠ 0) :
    twistorInvS s ≠ s := by
  unfold twistorInvS
  intro h
  have hc0 : starRingEnd ℂ s ≠ 0 := by simp [hs]
  have hmul : s * starRingEnd ℂ s = -1 := by
    have h1 : -(1 : ℂ) = s * starRingEnd ℂ s := (div_eq_iff hc0).mp h
    exact h1.symm
  have hre : (s * starRingEnd ℂ s).re = -1 := by rw [hmul]; simp
  rw [Complex.mul_conj, Complex.ofReal_re] at hre
  have hnn : 0 ≤ Complex.normSq s := Complex.normSq_nonneg s
  linarith

/-- The twistor involution intertwines our archimedean Frobenius with its inverse:
`τ(α s) = α⁻¹ τ(s)` for all `α > 0` and `s ∈ ℂ`. -/
theorem twistor_involution_frob_invert (α : ℝ) (hα : 0 < α) (s : ℂ) :
    twistorInvS ((α : ℂ) * s) = ((α⁻¹ : ℝ) : ℂ) * twistorInvS s := by
  unfold twistorInvS
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_inv]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  by_cases hs : s = 0
  · subst hs; simp
  · have hc0 : starRingEnd ℂ s ≠ 0 := by simp [hs]
    field_simp [hαC, hc0]

/-! ### 4. Quaternionic commutant `End_τ(O(1/2)) ≅ ℍ` inside `M_2(ℂ)` -/

/-- The skew-symmetric quaternionic structure matrix `J = [[0, -1], [1, 0]]`. -/
def quatJ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- A `2 × 2` complex matrix `A` commutes with the quaternionic anti-linear structure
`v ↦ J v̄` (i.e. `A J = J Ā`) if and only if `A 1 1 = conj (A 0 0)` and
`A 0 1 = -conj (A 1 0)`, characterizing `End_τ(O(1/2)) ≅ ℍ`. -/
theorem quaternion_commutant_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * quatJ = quatJ * A.map (starRingEnd ℂ) ↔
      A 1 1 = starRingEnd ℂ (A 0 0) ∧ A 0 1 = -starRingEnd ℂ (A 1 0) := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, quatJ, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.map_apply, mul_zero, mul_one, mul_neg, zero_mul, one_mul,
      neg_mul, zero_add, add_zero] at h00 h01
    refine ⟨?_, h00⟩
    have h01' : A 0 0 = starRingEnd ℂ (A 1 1) := by linear_combination -h01
    have h11 := congr_arg (starRingEnd ℂ) h01'
    simpa using h11.symm
  · rintro ⟨h11, h01⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, quatJ, h11, h01]

end AdelicPCM
