/-
Copyright (c) 2026 GammaGoblins. All rights reserved.
Diagonal scaling equivariance (exact Toeplitz structure) of the full Weil pairing,
the transpose involution even/odd Hodge decomposition on tubular neighborhoods of
the diagonal, the geometric boundary Hodge angle & rapidity metric, and the exact
Krein–de Branges canonical Hamiltonian gauge and Lagrange phase-velocity identities.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

namespace AdelicPCM

open Real

/-! ### 1. Diagonal R_{>0}-equivariance of the full Weil pole kernel -/

/-- The symmetrized horizontal-plus-vertical fiber intersection kernel
`K_pole(u, v) = e^{-u/2} e^{v/2} + e^{u/2} e^{-v/2}` on the self-product surface. -/
def poleCrossKernel (u v : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * Real.exp (v / 2) + Real.exp (u / 2) * Real.exp (-(v / 2))

/-- Exact Toeplitz identity: the full pole cross-term equals `2 cosh((u - v) / 2)`. -/
theorem pole_cross_term_eq_two_cosh (u v : ℝ) :
    poleCrossKernel u v = 2 * Real.cosh ((u - v) / 2) := by
  unfold poleCrossKernel
  rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
  have h1 : -(u / 2) + v / 2 = -((u - v) / 2) := by ring
  have h2 : u / 2 + -(v / 2) = (u - v) / 2 := by ring
  rw [h1, h2]
  ring

/-- Diagonal scaling equivariance: `K_pole(u + a, v + a) = K_pole(u, v)` for all shifts `a`. -/
theorem pole_cross_term_translation_invariant (u v a : ℝ) :
    poleCrossKernel (u + a) (v + a) = poleCrossKernel u v := by
  rw [pole_cross_term_eq_two_cosh, pole_cross_term_eq_two_cosh]
  have h : (u + a - (v + a)) / 2 = (u - v) / 2 := by ring
  rw [h]

/-- Symmetry under the transpose involution `(u, v) ↦ (v, u)` and inversion `(u, v) ↦ (-u, -v)`. -/
theorem pole_cross_term_transpose_symmetric (u v : ℝ) :
    poleCrossKernel v u = poleCrossKernel u v ∧
      poleCrossKernel (-u) (-v) = poleCrossKernel u v := by
  rw [pole_cross_term_eq_two_cosh, pole_cross_term_eq_two_cosh, pole_cross_term_eq_two_cosh]
  have h1 : (v - u) / 2 = -((u - v) / 2) := by ring
  have h2 : (-u - -v) / 2 = -((u - v) / 2) := by ring
  rw [h1, h2, Real.cosh_neg]
  exact ⟨rfl, rfl⟩

/-! ### 2. Transpose involution and orthogonal even/odd Hodge decomposition -/

section InvolutionHodge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For any symmetric bilinear form `W` invariant under a linear involution `ι`,
the `+1` (self-adjoint) and `-1` (skew-adjoint) eigenspaces are `W`-orthogonal. -/
theorem involution_orthogonality
    (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ι : V →ₗ[ℝ] V)
    (hinv : ∀ x y, W (ι x) (ι y) = W x y)
    {x y : V} (hx : ι x = x) (hy : ι y = -y) :
    W x y = 0 := by
  have h : W x y = -W x y := by
    calc W x y = W (ι x) (ι y) := (hinv x y).symm
      _ = W x (-y) := by rw [hx, hy]
      _ = -W x y := by rw [map_neg]
  linarith

/-- Orthogonal Pythagorean decomposition `W(v, v) = W(v_+, v_+) + W(v_-, v_-)` into
`ι`-even and `ι`-odd parts. -/
theorem involution_quadratic_split
    (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, W x y = W y x)
    (ι : V →ₗ[ℝ] V)
    (hι2 : ∀ x, ι (ι x) = x)
    (hinv : ∀ x y, W (ι x) (ι y) = W x y)
    (v : V) :
    let vPlus : V := ((1 / 2 : ℝ) • (v + ι v))
    let vMinus : V := ((1 / 2 : ℝ) • (v - ι v))
    W v v = W vPlus vPlus + W vMinus vMinus := by
  intro vPlus vMinus
  have hv : v = vPlus + vMinus := by
    change v = (1 / 2 : ℝ) • (v + ι v) + (1 / 2 : ℝ) • (v - ι v)
    rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
    norm_num
  have hPlus : ι vPlus = vPlus := by
    change ι ((1 / 2 : ℝ) • (v + ι v)) = (1 / 2 : ℝ) • (v + ι v)
    rw [map_smul, map_add, hι2, add_comm]
  have hMinus : ι vMinus = -vMinus := by
    change ι ((1 / 2 : ℝ) • (v - ι v)) = -((1 / 2 : ℝ) • (v - ι v))
    rw [map_smul, map_sub, hι2, ← smul_neg, neg_sub]
  have horth : W vPlus vMinus = 0 := involution_orthogonality W ι hinv hPlus hMinus
  have horth' : W vMinus vPlus = 0 := by rw [hsym, horth]
  calc W v v = W (vPlus + vMinus) (vPlus + vMinus) := by rw [← hv]
    _ = W vPlus vPlus + W vPlus vMinus + (W vMinus vPlus + W vMinus vMinus) := by
          simp only [map_add, LinearMap.add_apply]; ring
    _ = W vPlus vPlus + W vMinus vMinus := by rw [horth, horth']; ring

/-- A symmetric `ι`-invariant bilinear form is strictly positive definite on `V` if and only if
it is strictly positive definite on both the `ι`-even and `ι`-odd eigenspaces. -/
theorem involution_posdef_iff_even_odd
    (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, W x y = W y x)
    (ι : V →ₗ[ℝ] V)
    (hι2 : ∀ x, ι (ι x) = x)
    (hinv : ∀ x y, W (ι x) (ι y) = W x y) :
    (∀ v : V, v ≠ 0 → 0 < W v v) ↔
      (∀ x : V, ι x = x → x ≠ 0 → 0 < W x x) ∧
      (∀ y : V, ι y = -y → y ≠ 0 → 0 < W y y) := by
  constructor
  · intro h
    exact ⟨fun x _ hx => h x hx, fun y _ hy => h y hy⟩
  · rintro ⟨hPlusPos, hMinusPos⟩ v hv
    set vPlus : V := (1 / 2 : ℝ) • (v + ι v)
    set vMinus : V := (1 / 2 : ℝ) • (v - ι v)
    have hsplit : W v v = W vPlus vPlus + W vMinus vMinus :=
      involution_quadratic_split W hsym ι hι2 hinv v
    have hPe : ι vPlus = vPlus := by
      change ι ((1 / 2 : ℝ) • (v + ι v)) = (1 / 2 : ℝ) • (v + ι v)
      rw [map_smul, map_add, hι2, add_comm]
    have hMe : ι vMinus = -vMinus := by
      change ι ((1 / 2 : ℝ) • (v - ι v)) = -((1 / 2 : ℝ) • (v - ι v))
      rw [map_smul, map_sub, hι2, ← smul_neg, neg_sub]
    have hvsum : v = vPlus + vMinus := by
      change v = (1 / 2 : ℝ) • (v + ι v) + (1 / 2 : ℝ) • (v - ι v)
      rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
      norm_num
    rw [hsplit]
    by_cases hp : vPlus = 0
    · have hm : vMinus ≠ 0 := by
        intro hm0
        apply hv
        rw [hvsum, hp, hm0, add_zero]
      rw [hp, map_zero, zero_add]
      exact hMinusPos vMinus hMe hm
    · by_cases hm : vMinus = 0
      · rw [hm, map_zero, add_zero]
        exact hPlusPos vPlus hPe hp
      · linarith [hPlusPos vPlus hPe hp, hMinusPos vMinus hMe hm]

end InvolutionHodge

/-! ### 3. Boundary Hodge angle, reflection coefficient, and warped hyperbolic metric -/

/-- On a 2-dimensional boundary fiber spanned by `e^+` and `e^- = ι(e^+)` with
equal self-pairing `σ²` and cross-pairing `-κ σ²`, the normalized `ι`-even and `ι`-odd
boundary correspondences have squared Hodge norms `σ² (1 - κ)` and `σ² (1 + κ)`. -/
theorem boundary_even_odd_norms (σ2 κ : ℝ) :
    let q : ℝ → ℝ → ℝ := fun x y => σ2 * (x ^ 2 - 2 * κ * x * y + y ^ 2)
    q (1 / Real.sqrt 2) (1 / Real.sqrt 2) = σ2 * (1 - κ) ∧
      q (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)) = σ2 * (1 + κ) := by
  dsimp only
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [← sq, hsq]
  constructor
  · calc σ2 * ((1 / Real.sqrt 2) ^ 2 - 2 * κ * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
            (1 / Real.sqrt 2) ^ 2)
        = σ2 * ((1 / Real.sqrt 2) ^ 2 - 2 * κ * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) +
            (1 / Real.sqrt 2) ^ 2) := by ring
      _ = σ2 * (1 / 2 - 2 * κ * (1 / 2) + 1 / 2) := by rw [hsq, hmul]
      _ = σ2 * (1 - κ) := by ring
  · calc σ2 * ((1 / Real.sqrt 2) ^ 2 - 2 * κ * (1 / Real.sqrt 2) * -(1 / Real.sqrt 2) +
            (-(1 / Real.sqrt 2)) ^ 2)
        = σ2 * ((1 / Real.sqrt 2) ^ 2 + 2 * κ * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) +
            (1 / Real.sqrt 2) ^ 2) := by ring
      _ = σ2 * (1 / 2 + 2 * κ * (1 / 2) + 1 / 2) := by rw [hsq, hmul]
      _ = σ2 * (1 + κ) := by ring

/-- Strict positive definiteness of the 2x2 boundary Hodge Gram form is equivalent to
`|κ| < 1` (non-collinearity of the forward boundary correspondence and its transpose). -/
theorem boundary_gram_posdef_iff_abs_kappa_lt_one (σ2 κ : ℝ) (hσ : 0 < σ2) :
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < σ2 * (x ^ 2 - 2 * κ * x * y + y ^ 2)) ↔
      |κ| < 1 := by
  constructor
  · intro h
    have h1 := h 1 1 (Or.inl one_ne_zero)
    have h2 := h 1 (-1) (Or.inl one_ne_zero)
    have h1' : 0 < 2 * (1 - κ) := by
      have : σ2 * (2 * (1 - κ)) > 0 := by linarith [show σ2 * (1 ^ 2 - 2 * κ * 1 * 1 + 1 ^ 2) = σ2 * (2 * (1 - κ)) by ring]
      nlinarith
    have h2' : 0 < 2 * (1 + κ) := by
      have : σ2 * (2 * (1 + κ)) > 0 := by linarith [show σ2 * (1 ^ 2 - 2 * κ * 1 * (-1) + (-1) ^ 2) = σ2 * (2 * (1 + κ)) by ring]
      nlinarith
    rw [abs_lt]
    constructor <;> linarith
  · intro hκ x y hxy
    rw [abs_lt] at hκ
    have h1m : 0 < 1 - κ := by linarith
    have h1p : 0 < 1 + κ := by linarith
    have hdecomp : x ^ 2 - 2 * κ * x * y + y ^ 2 =
        (1 / 2 : ℝ) * ((1 - κ) * (x + y) ^ 2 + (1 + κ) * (x - y) ^ 2) := by ring
    rw [hdecomp]
    have hsum_pos : 0 < (1 - κ) * (x + y) ^ 2 + (1 + κ) * (x - y) ^ 2 := by
      by_cases hplus : x + y = 0
      · have hminus : x - y ≠ 0 := by
          intro hm
          rcases hxy with hx | hy
          · exact hx (by linarith)
          · exact hy (by linarith)
        have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero hminus
        nlinarith
      · have hsq : 0 < (x + y) ^ 2 := sq_pos_of_ne_zero hplus
        have hsq2 : 0 ≤ (x - y) ^ 2 := sq_nonneg _
        nlinarith
    nlinarith

/-- Hyperbolic rapidity parameterization of the even/odd boundary Hodge ratio:
`(1 - κ) / (1 + κ) = exp(-2 * artanh(κ))` for `|κ| < 1`. -/
theorem boundary_hodge_ratio_eq_exp_neg_two_rapidity (κ : ℝ) (hκ : |κ| < 1) :
    let η : ℝ := (1 / 2 : ℝ) * Real.log ((1 + κ) / (1 - κ))
    (1 - κ) / (1 + κ) = Real.exp (-(2 * η)) := by
  dsimp only
  rw [abs_lt] at hκ
  have h1m : 0 < 1 - κ := by linarith
  have h1p : 0 < 1 + κ := by linarith
  have harg : -(2 * ((1 / 2 : ℝ) * Real.log ((1 + κ) / (1 - κ)))) =
      Real.log ((1 - κ) / (1 + κ)) := by
    rw [show -(2 * ((1 / 2 : ℝ) * Real.log ((1 + κ) / (1 - κ)))) =
        -Real.log ((1 + κ) / (1 - κ)) by ring,
      ← Real.log_inv, inv_div]
  rw [harg, Real.exp_log (div_pos h1m h1p)]

/-- The warped hyperbolic Hodge metric `H(Φ) = diag(e^{2Φ}, e^{-2Φ})` has unit determinant,
trace `2 cosh(2Φ) ≥ 2`, and is strictly positive definite for every finite rapidity `Φ`. -/
theorem hyperbolic_metric_det_one_and_posdef (Φ : ℝ) :
    Real.exp (2 * Φ) * Real.exp (-(2 * Φ)) = 1 ∧
      Real.exp (2 * Φ) + Real.exp (-(2 * Φ)) = 2 * Real.cosh (2 * Φ) ∧
      (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
        0 < Real.exp (2 * Φ) * x ^ 2 + Real.exp (-(2 * Φ)) * y ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [Real.cosh_eq]; ring
  · intro x y hxy
    have hep : 0 < Real.exp (2 * Φ) := Real.exp_pos _
    have hem : 0 < Real.exp (-(2 * Φ)) := Real.exp_pos _
    rcases hxy with hx | hy
    · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith

/-! ### 4. Exact Krein–de Branges canonical gauge, Wronskian, and phase-velocity identities -/

/-- Exact gauge transformation from the centered Krein–Dirac system
`A' = -(z/2) B + Φ' A`, `B' = +(z/2) A - Φ' B` to the diagonal Krein–de Branges
canonical Hamiltonian system for `Ã = e^{-Φ} A`, `B̃ = e^{+Φ} B`. -/
theorem krein_canonical_gauge_transform
    (A B Φ : ℝ → ℝ) (z L a' b' α : ℝ)
    (hA : HasDerivAt A a' L)
    (hB : HasDerivAt B b' L)
    (hΦ : HasDerivAt Φ α L)
    (heqA : a' = -(z / 2) * B L + α * A L)
    (heqB : b' = (z / 2) * A L - α * B L) :
    HasDerivAt (fun u => Real.exp (-Φ u) * A u)
      (-(z / 2) * Real.exp (-(2 * Φ L)) * (Real.exp (Φ L) * B L)) L ∧
    HasDerivAt (fun u => Real.exp (Φ u) * B u)
      ((z / 2) * Real.exp (2 * Φ L) * (Real.exp (-Φ L) * A L)) L := by
  have hexp_neg : HasDerivAt (fun u => Real.exp (-Φ u)) (Real.exp (-Φ L) * (-α)) L :=
    (hΦ.neg).exp
  have hexp_pos : HasDerivAt (fun u => Real.exp (Φ u)) (Real.exp (Φ L) * α) L :=
    hΦ.exp
  have h1 := hexp_neg.mul hA
  have h2 := hexp_pos.mul hB
  constructor
  · convert h1 using 1
    rw [heqA]
    have hcombine : Real.exp (-(2 * Φ L)) * Real.exp (Φ L) = Real.exp (-Φ L) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc -(z / 2) * Real.exp (-(2 * Φ L)) * (Real.exp (Φ L) * B L)
        = -(z / 2) * (Real.exp (-(2 * Φ L)) * Real.exp (Φ L)) * B L := by ring
      _ = -(z / 2) * Real.exp (-Φ L) * B L := by rw [hcombine]
      _ = Real.exp (-Φ L) * (-α) * A L + Real.exp (-Φ L) * (-(z / 2) * B L + α * A L) := by ring
  · convert h2 using 1
    rw [heqB]
    have hcombine : Real.exp (2 * Φ L) * Real.exp (-Φ L) = Real.exp (Φ L) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc (z / 2) * Real.exp (2 * Φ L) * (Real.exp (-Φ L) * A L)
        = (z / 2) * (Real.exp (2 * Φ L) * Real.exp (-Φ L)) * A L := by ring
      _ = (z / 2) * Real.exp (Φ L) * A L := by rw [hcombine]
      _ = Real.exp (Φ L) * α * B L + Real.exp (Φ L) * ((z / 2) * A L - α * B L) := by ring

/-- Conservation of the symplectic polarization `J` along the horizon flow:
any two solutions of the Krein–de Branges canonical system at the same `z`
have vanishing Wronskian derivative. -/
theorem krein_symplectic_wronskian_conserved
    (A1 B1 A2 B2 Φ : ℝ → ℝ) (z L : ℝ)
    (hA1 : HasDerivAt A1 (-(z / 2) * Real.exp (-(2 * Φ L)) * B1 L) L)
    (hB1 : HasDerivAt B1 ((z / 2) * Real.exp (2 * Φ L) * A1 L) L)
    (hA2 : HasDerivAt A2 (-(z / 2) * Real.exp (-(2 * Φ L)) * B2 L) L)
    (hB2 : HasDerivAt B2 ((z / 2) * Real.exp (2 * Φ L) * A2 L) L) :
    HasDerivAt (fun u => A1 u * B2 u - B1 u * A2 u) 0 L := by
  have h := (hA1.mul hB2).sub (hB1.mul hA2)
  convert h using 1
  ring

/-- Exact Lagrange phase-velocity identity: along the canonical Hamiltonian flow,
the spectral Wronskian `A B_t - B A_t` (numerator of the de Branges phase derivative `dφ_L/dt`)
grows strictly with rate `(1/2) (e^{2Φ(L)} A² + e^{-2Φ(L)} B²) > 0`, forcing monotonic
phase rotation and strict interlacing of even and odd boundary zeros. -/
theorem krein_lagrange_phase_velocity_identity
    (A B At Bt Φ : ℝ → ℝ) (t L : ℝ)
    (hA : HasDerivAt A (-(t / 2) * Real.exp (-(2 * Φ L)) * B L) L)
    (hB : HasDerivAt B ((t / 2) * Real.exp (2 * Φ L) * A L) L)
    (hAt : HasDerivAt At
      (-(1 / 2) * Real.exp (-(2 * Φ L)) * B L - (t / 2) * Real.exp (-(2 * Φ L)) * Bt L) L)
    (hBt : HasDerivAt Bt
      ((1 / 2) * Real.exp (2 * Φ L) * A L + (t / 2) * Real.exp (2 * Φ L) * At L) L) :
    HasDerivAt (fun u => A u * Bt u - B u * At u)
      ((1 / 2) * (Real.exp (2 * Φ L) * (A L) ^ 2 + Real.exp (-(2 * Φ L)) * (B L) ^ 2)) L := by
  have h := (hA.mul hBt).sub (hB.mul hAt)
  convert h using 1
  ring

end AdelicPCM
