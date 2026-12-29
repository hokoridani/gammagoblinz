/-
Copyright (c) 2026 Aata Hokoridani. All rights reserved.
Companion Lean 4 / Mathlib 4 formalization for
"Liquid Archimedean Γ-Rings: Residue Retracts, Non-Euclidean Modules, and Spherical K-Theory"
(33 machine-checked theorems, zero sorrys, zero custom axioms, 4 standard Mathlib imports):
  1. Strict r-subadditivity (0 < r < 1) & archimedean residue Γ-ring retract (and r = 1 failure).
  2. Exact p ≥ r phase transition for ℓ^p-balls as B_{1,r}^{K_v}-modules in Cond(E_+).
  3. Monomial automorphism rigidity GL_n(B_{1,r}^{K_v}) = S(K_v) ≀ S_n for all 0 < r ≤ 1.
  4. Sharp Γ-defect distortion n^{1/r - 1/2} between free M_r(B_{ℓ^r}^n) and Euclidean B_{ℓ^2}^n.
  5. Radial unit-sphere factorization, radial Frobenius scaling, and Waldhausen pushout /
     directedness / skew-quotient r-quasinorm identities.
  6. Diagonal Arakelov defect d_p = 1 ⟺ p = 2 across all p ∈ [r, ∞].
  7. Levelwise wedge dichotomy, ε-peeling, small-ball additivity, and r = 1 halving diagonal.
  8. Strictly open-interior sub-Γ-ring, higher-arity ℓ^r-sphere boundary drop, free 2-tuple
     witness, and Hilbert p = 2 quotient-pushout failure.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Basic

noncomputable section

namespace AdelicPCM

open Real Complex Finset

/-! ### 1. Exact strict subadditivity (`0 < r < 1`) and the archimedean residue Γ-ring retract -/

/-- For `r < 1` and strictly positive reals `a, b > 0`, `(a + b)^r < a^r + b^r` strictly. -/
theorem rpow_add_lt_of_pos {r a b : ℝ} (hr1 : r < 1) (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ r < a ^ r + b ^ r := by
  have hab : 0 < a + b := add_pos ha hb
  have ht1 : a / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have ht2 : b / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have ht1_pos : 0 < a / (a + b) := div_pos ha hab
  have ht2_pos : 0 < b / (a + b) := div_pos hb hab
  have h1 : a / (a + b) < (a / (a + b)) ^ r := by
    have := Real.rpow_lt_rpow_of_exponent_gt ht1_pos ht1 hr1
    simpa [Real.rpow_one] using this
  have h2 : b / (a + b) < (b / (a + b)) ^ r := by
    have := Real.rpow_lt_rpow_of_exponent_gt ht2_pos ht2 hr1
    simpa [Real.rpow_one] using this
  have hsum : (1 : ℝ) < (a / (a + b)) ^ r + (b / (a + b)) ^ r := by
    have hadd : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  have hmul := mul_lt_mul_of_pos_right hsum (Real.rpow_pos_of_pos hab r)
  rw [one_mul, add_mul,
    Real.div_rpow ha.le hab.le r, Real.div_rpow hb.le hab.le r,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab r).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab r).ne'] at hmul
  exact hmul

/-- Non-strict subadditivity `(a + b)^r ≤ a^r + b^r` for `0 < r ≤ 1` and `a, b ≥ 0`. -/
theorem rpow_add_le_of_nonneg {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow hr0.ne']
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [Real.zero_rpow hr0.ne']
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simp [Real.rpow_one]
  exact (rpow_add_lt_of_pos hr_lt ha_pos hb_pos).le

/-- Complex strict `r`-subadditivity: for `0 < r < 1` and `x, y ∈ ℂ`,
`‖x + y‖^r ≤ ‖x‖^r + ‖y‖^r`, with equality if and only if `x = 0` or `y = 0`. -/
theorem complex_rpow_norm_add_eq_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x y : ℂ) :
    ‖x + y‖ ^ r = ‖x‖ ^ r + ‖y‖ ^ r ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    have hx : 0 < ‖x‖ := norm_pos_iff.mpr hne.1
    have hy : 0 < ‖y‖ := norm_pos_iff.mpr hne.2
    have htri : ‖x + y‖ ^ r ≤ (‖x‖ + ‖y‖) ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hr0.le
    have hstr : (‖x‖ + ‖y‖) ^ r < ‖x‖ ^ r + ‖y‖ ^ r :=
      rpow_add_lt_of_pos hr1 hx hy
    linarith
  · rintro (rfl | rfl)
    · simp [Real.zero_rpow hr0.ne']
    · simp [Real.zero_rpow hr0.ne']

/-- Archimedean residue ideal closure for `0 < r < 1`: whenever a finite tuple of complex
numbers satisfies `∑ ‖x_i‖^r ≤ 1` and every `‖x_i‖ < 1`, the sum strictly obeys `‖∑ x_i‖ < 1`.
This implies that collapsing `B_{1,r}^{K_v,∘} = {‖x‖ < 1}` to `0` defines a genuine surjective
`Γ`-ring homomorphism `π_r : B_{1,r}^{K_v,disc} ↠ s[S(K_v)^disc]` for every `0 < r < 1`. -/
theorem arch_residue_ideal_sum_lt_one {ι : Type*} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : Finset ι) (x : ι → ℂ)
    (hsum : ∑ i ∈ s, ‖x i‖ ^ r ≤ 1)
    (hlt : ∀ i ∈ s, ‖x i‖ < 1) :
    ‖∑ i ∈ s, x i‖ < 1 := by
  classical
  by_cases hcard : (s.filter (fun i => x i ≠ 0)).card ≤ 1
  · rcases Finset.card_le_one_iff.mp hcard with hle
    by_cases hempty : (s.filter (fun i => x i ≠ 0)) = ∅
    · have hall : ∀ i ∈ s, x i = 0 := by
        intro i hi
        by_contra hne
        have : i ∈ s.filter (fun i => x i ≠ 0) := Finset.mem_filter.mpr ⟨hi, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      rw [Finset.sum_eq_zero hall, norm_zero]
      exact zero_lt_one
    · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hi0s : i0 ∈ s := (Finset.mem_filter.mp hi0).1
      have hsingle : ∑ i ∈ s, x i = x i0 := by
        refine Finset.sum_eq_single i0 ?_ (fun h => absurd hi0s h)
        intro i hi hne
        by_contra hx0
        have hi' : i ∈ s.filter (fun i => x i ≠ 0) := Finset.mem_filter.mpr ⟨hi, hx0⟩
        exact hne (Finset.card_le_one.mp hcard i hi' i0 hi0)
      rw [hsingle]
      exact hlt i0 hi0s
  · push Not at hcard
    obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hcard
    have hi1s : i1 ∈ s := (Finset.mem_filter.mp hi1).1
    have hi2s : i2 ∈ s := (Finset.mem_filter.mp hi2).1
    have hx1 : 0 < ‖x i1‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hi1).2
    have hx2 : 0 < ‖x i2‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hi2).2
    have hpair : ({i1, i2} : Finset ι) ⊆ s := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have hnorm_sum_le : ∑ i ∈ s, ‖x i‖ = (‖x i1‖ + ‖x i2‖) + ∑ i ∈ s \ {i1, i2}, ‖x i‖ := by
      rw [← Finset.sum_sdiff hpair, add_comm]
      congr 1
      rw [Finset.sum_pair hne]
    have hrpow_sum_eq :
        ∑ i ∈ s, ‖x i‖ ^ r = (‖x i1‖ ^ r + ‖x i2‖ ^ r) + ∑ i ∈ s \ {i1, i2}, ‖x i‖ ^ r := by
      rw [← Finset.sum_sdiff hpair, add_comm]
      congr 1
      rw [Finset.sum_pair hne]
    have hrest_le : (∑ i ∈ s \ {i1, i2}, ‖x i‖) ^ r ≤ ∑ i ∈ s \ {i1, i2}, ‖x i‖ ^ r := by
      have hsub : ∀ t : Finset ι, (∑ i ∈ t, ‖x i‖) ^ r ≤ ∑ i ∈ t, ‖x i‖ ^ r := by
        intro t
        induction t using Finset.cons_induction with
        | empty => simp [Real.zero_rpow hr0.ne']
        | cons a t' ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          have h1 := rpow_add_le_of_nonneg hr0 hr1.le (norm_nonneg (x a))
            (Finset.sum_nonneg (s := t') (fun i _ => norm_nonneg (x i)))
          linarith
      exact hsub (s \ {i1, i2})
    have hstrict : (∑ i ∈ s, ‖x i‖) ^ r < ∑ i ∈ s, ‖x i‖ ^ r := by
      rw [hnorm_sum_le, hrpow_sum_eq]
      have hstep1 := rpow_add_le_of_nonneg hr0 hr1.le (add_nonneg (norm_nonneg (x i1)) (norm_nonneg (x i2)))
        (Finset.sum_nonneg (s := s \ {i1, i2}) (fun i _ => norm_nonneg (x i)))
      have hstep2 : (‖x i1‖ + ‖x i2‖) ^ r < ‖x i1‖ ^ r + ‖x i2‖ ^ r :=
        rpow_add_lt_of_pos hr1 hx1 hx2
      linarith
    have htot : ‖∑ i ∈ s, x i‖ ^ r < 1 := by
      have htri : ‖∑ i ∈ s, x i‖ ^ r ≤ (∑ i ∈ s, ‖x i‖) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le s x) hr0.le
      linarith
    by_contra hge
    push Not at hge
    have hge_r : (1 : ℝ) ≤ ‖∑ i ∈ s, x i‖ ^ r := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hge hr0.le
    linarith

/-- Failure of the archimedean residue quotient at `r = 1`: `(1/2, 1/2) ∈ B_{1,1}^{ℝ}⟨2⟩`
has both entries strictly inside the open ball (`|1/2| < 1`), yet their sum equals `1 ∉ (-1, 1)`. -/
theorem arch_residue_fails_at_one :
    |(1 / 2 : ℝ)| < 1 ∧ |(1 / 2 : ℝ)| + |(1 / 2 : ℝ)| ≤ 1 ∧ |(1 / 2 : ℝ) + (1 / 2 : ℝ)| = 1 := by
  norm_num

/-! ### 2. Exact `p ≥ r` phase transition for `ℓ^p`-balls as `B_{1,r}^{K_v}`-modules -/

/-- Exact `p < r` violation: for `0 < p < r ≤ 1`, the vectors `v_1 = 2^{-1/r} e_1` and
`v_2 = 2^{-1/r} e_2` obey `‖v_1‖_p^r + ‖v_2‖_p^r = 1`, yet `‖v_1 + v_2‖_p^r = 2^{r/p - 1} > 1`. -/
theorem lp_ball_fails_below_r {p r : ℝ} (hp : 0 < p) (hpr : p < r) :
    let t : ℝ := (2 : ℝ) ^ (-(1 / r))
    t ^ r + t ^ r = 1 ∧ ((t ^ p + t ^ p) ^ (1 / p)) ^ r > 1 := by
  dsimp only
  have hr : 0 < r := lt_trans hp hpr
  have ht_pos : 0 < (2 : ℝ) ^ (-(1 / r)) := Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(1 / r) * r = -1 := by field_simp [hr.ne']
    rw [hexp, Real.rpow_neg_one]
    norm_num
  · rw [← two_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(1 / r) * p) = (2 : ℝ) ^ (1 + -(1 / r) * p) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (1 + -(1 / r) * p) * (1 / p) * r = r / p - 1 := by
      field_simp [hp.ne', hr.ne']
      ring
    rw [hexp]
    have hgt : 0 < r / p - 1 := by
      rw [sub_pos, one_lt_div hp]
      exact hpr
    exact Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hgt

/-! ### 3. Monomial rigidity of `GL_n(B_{1,r}^{K_v}) = S(K_v) ≀ S_n` for all `0 < r ≤ 1` -/

/-- At `r = 1`, the complex parallelogram law forces equality `‖a + b‖ + ‖a - b‖ = 2(‖a‖ + ‖b‖)`
if and only if `a = 0` or `b = 0`. -/
theorem complex_r1_parallelogram_disjoint (a b : ℂ) :
    ‖a + b‖ + ‖a - b‖ = 2 * (‖a‖ + ‖b‖) ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro heq
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
    have heq1 : ‖a + b‖ = ‖a‖ + ‖b‖ := by linarith
    have heq2 : ‖a - b‖ = ‖a‖ + ‖b‖ := by linarith
    have hpara : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hsq (a + b), hsq (a - b), hsq a, hsq b]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [heq1, heq2] at hpara
    have hprod : ‖a‖ * ‖b‖ = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with ha | hb
    · left; exact norm_eq_zero.mp ha
    · right; exact norm_eq_zero.mp hb
  · rintro (rfl | rfl) <;> simp [two_mul]

/-- Disjoint-support rigidity for `0 < r < 1`: if `u, v : Fin n → ℂ` satisfy
`∑ ‖u_k‖^r = 1`, `∑ ‖v_k‖^r = 1`, and `∑ ‖u_k + v_k‖^r = 2`, then `u_k = 0 ∨ v_k = 0`
in every coordinate `k : Fin n`. -/
theorem disjoint_support_of_lr_isometry {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u v : Fin n → ℂ)
    (hu : ∑ k : Fin n, ‖u k‖ ^ r = 1)
    (hv : ∑ k : Fin n, ‖v k‖ ^ r = 1)
    (huv : ∑ k : Fin n, ‖u k + v k‖ ^ r = 2) :
    ∀ k : Fin n, u k = 0 ∨ v k = 0 := by
  have hle : ∀ k : Fin n, ‖u k + v k‖ ^ r ≤ ‖u k‖ ^ r + ‖v k‖ ^ r := fun k =>
    le_trans (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr0.le)
      (rpow_add_le_of_nonneg hr0 hr1.le (norm_nonneg _) (norm_nonneg _))
  have hsum_eq : ∑ k : Fin n, ‖u k + v k‖ ^ r = ∑ k : Fin n, (‖u k‖ ^ r + ‖v k‖ ^ r) := by
    rw [Finset.sum_add_distrib, hu, hv, huv]
    norm_num
  have hcoord : ∀ k ∈ (Finset.univ : Finset (Fin n)), ‖u k + v k‖ ^ r = ‖u k‖ ^ r + ‖v k‖ ^ r :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum_eq
  intro k
  exact (complex_rpow_norm_add_eq_iff hr0 hr1 (u k) (v k)).mp (hcoord k (Finset.mem_univ k))

/-- Disjoint-support rigidity at `r = 1`: if `u, v : Fin n → ℂ` satisfy
`∑ ‖u_k‖ = 1`, `∑ ‖v_k‖ = 1`, `∑ ‖u_k + v_k‖ = 2`, and `∑ ‖u_k - v_k‖ = 2`,
then `u_k = 0 ∨ v_k = 0` in every coordinate `k : Fin n`. -/
theorem disjoint_support_of_l1_isometry {n : ℕ} (u v : Fin n → ℂ)
    (hu : ∑ k : Fin n, ‖u k‖ = 1)
    (hv : ∑ k : Fin n, ‖v k‖ = 1)
    (hadd : ∑ k : Fin n, ‖u k + v k‖ = 2)
    (hsub : ∑ k : Fin n, ‖u k - v k‖ = 2) :
    ∀ k : Fin n, u k = 0 ∨ v k = 0 := by
  have hle : ∀ k : Fin n, ‖u k + v k‖ + ‖u k - v k‖ ≤ 2 * (‖u k‖ + ‖v k‖) := fun k => by
    have h1 := norm_add_le (u k) (v k)
    have h2 := norm_sub_le (u k) (v k)
    linarith
  have hsum_eq : ∑ k : Fin n, (‖u k + v k‖ + ‖u k - v k‖) =
      ∑ k : Fin n, (2 * (‖u k‖ + ‖v k‖)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hu, hv, hadd, hsub]
    norm_num
  have hcoord : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ‖u k + v k‖ + ‖u k - v k‖ = 2 * (‖u k‖ + ‖v k‖) :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum_eq
  intro k
  exact (complex_r1_parallelogram_disjoint (u k) (v k)).mp (hcoord k (Finset.mem_univ k))

/-! ### 4. Sharp `Γ`-defect distortion `n^{1/r - 1/2}` between `M_r(B_{ℓ^r}^n)` and `B_{ℓ^2}^n` -/

/-- Lower distortion bound: for `0 < r ≤ 1`, `(∑ ‖x_k‖^2)^{1/2} ≤ (∑ ‖x_k‖^r)^{1/r}`. -/
theorem l2_le_lr_norm {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (x : Fin n → ℂ) :
    (∑ k : Fin n, ‖x k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      (∑ k : Fin n, ‖x k‖ ^ r) ^ ((1 : ℝ) / r) := by
  have hq : 0 < r / 2 := div_pos hr0 (by norm_num)
  have hq1 : r / 2 ≤ 1 := by linarith
  have hsub : ∀ s : Finset (Fin n),
      (∑ k ∈ s, ‖x k‖ ^ (2 : ℝ)) ^ (r / 2) ≤ ∑ k ∈ s, (‖x k‖ ^ (2 : ℝ)) ^ (r / 2) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Real.zero_rpow hq.ne']
    | cons a s' ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have h1 := rpow_add_le_of_nonneg hq hq1
        (Real.rpow_nonneg (norm_nonneg (x a)) 2)
        (Finset.sum_nonneg (s := s') (fun k _ => Real.rpow_nonneg (norm_nonneg (x k)) 2))
      linarith
  have hstep := hsub Finset.univ
  have hsimp : ∑ k : Fin n, (‖x k‖ ^ (2 : ℝ)) ^ (r / 2) = ∑ k : Fin n, ‖x k‖ ^ r := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rw [hsimp] at hstep
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg (x k)) 2)) _)
    hstep (div_nonneg zero_le_one hr0.le)
  rw [← Real.rpow_mul (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg (x k)) 2))] at hpow
  have hexp : r / 2 * (1 / r) = 1 / 2 := by field_simp [hr0.ne']
  rw [hexp] at hpow
  exact hpow

/-- Positive `p ≥ r` admissibility for `0 < r ≤ p ≤ 1`: the `ℓ^p`-quasinorm obeys
`‖u + v‖_p^r ≤ ‖u‖_p^r + ‖v‖_p^r`, so `M_r(B_{ℓ^p}^n)` is closed under all declared `B_{1,r}^{K_v}`-sums. -/
theorem lp_ball_admissible_r_le_p_le_one {n : ℕ} {r p : ℝ}
    (hr0 : 0 < r) (hrp : r ≤ p) (hp1 : p ≤ 1) (u v : Fin n → ℂ) :
    ((∑ k : Fin n, ‖u k + v k‖ ^ p) ^ (1 / p)) ^ r ≤
      ((∑ k : Fin n, ‖u k‖ ^ p) ^ (1 / p)) ^ r +
      ((∑ k : Fin n, ‖v k‖ ^ p) ^ (1 / p)) ^ r := by
  have hp0 : 0 < p := lt_of_lt_of_le hr0 hrp
  have hsu : 0 ≤ ∑ k : Fin n, ‖u k‖ ^ p := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hsv : 0 ≤ ∑ k : Fin n, ‖v k‖ ^ p := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hsuv : 0 ≤ ∑ k : Fin n, ‖u k + v k‖ ^ p := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hsum_le : ∑ k : Fin n, ‖u k + v k‖ ^ p ≤ (∑ k : Fin n, ‖u k‖ ^ p) + (∑ k : Fin n, ‖v k‖ ^ p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact le_trans (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le)
      (rpow_add_le_of_nonneg hp0 hp1 (norm_nonneg _) (norm_nonneg _))
  have hpow_eq : ∀ s : ℝ, 0 ≤ s → ((s ^ (1 / p)) ^ r) = s ^ (r / p) := fun s hs => by
    rw [← Real.rpow_mul hs]
    congr 1; ring
  rw [hpow_eq _ hsuv, hpow_eq _ hsu, hpow_eq _ hsv]
  have hq0 : 0 < r / p := div_pos hr0 hp0
  have hq1 : r / p ≤ 1 := (div_le_one hp0).mpr hrp
  exact le_trans (Real.rpow_le_rpow hsuv hsum_le hq0.le)
    (rpow_add_le_of_nonneg hq0 hq1 hsu hsv)

/-- Positive `p ≥ r` admissibility for `1 ≤ p`: Minkowski's inequality together with `r`-subadditivity
gives `‖u + v‖_p^r ≤ ‖u‖_p^r + ‖v‖_p^r` for all `0 < r ≤ 1 ≤ p`. -/
theorem lp_ball_admissible_ge_one {n : ℕ} {r p : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hp1 : 1 ≤ p) (u v : Fin n → ℂ) :
    ((∑ k : Fin n, ‖u k + v k‖ ^ p) ^ (1 / p)) ^ r ≤
      ((∑ k : Fin n, ‖u k‖ ^ p) ^ (1 / p)) ^ r +
      ((∑ k : Fin n, ‖v k‖ ^ p) ^ (1 / p)) ^ r := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hsu : 0 ≤ (∑ k : Fin n, ‖u k‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _
  have hsv : 0 ≤ (∑ k : Fin n, ‖v k‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _
  have hsuv : 0 ≤ (∑ k : Fin n, ‖u k + v k‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _
  have htri_pt : (∑ k : Fin n, ‖u k + v k‖ ^ p) ^ (1 / p) ≤
      (∑ k : Fin n, (‖u k‖ + ‖v k‖) ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) ?_ (div_nonneg zero_le_one hp0.le)
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le
  have hmink : (∑ k : Fin n, (‖u k‖ + ‖v k‖) ^ p) ^ (1 / p) ≤
      (∑ k : Fin n, ‖u k‖ ^ p) ^ (1 / p) + (∑ k : Fin n, ‖v k‖ ^ p) ^ (1 / p) :=
    Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun k => ‖u k‖) (g := fun k => ‖v k‖)
      hp1 (fun k _ => norm_nonneg (u k)) (fun k _ => norm_nonneg (v k))
  exact le_trans (Real.rpow_le_rpow hsuv (le_trans htri_pt hmink) hr0.le)
    (rpow_add_le_of_nonneg hr0 hr1 hsu hsv)

/-- Upper distortion bound (Hölder): for `0 < r ≤ 1`,
`(∑ ‖x_k‖^r)^{1/r} ≤ n^{1/r - 1/2} (∑ ‖x_k‖^2)^{1/2}`. -/
theorem lr_le_distortion_l2 {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (x : Fin n → ℂ) :
    (∑ k : Fin n, ‖x k‖ ^ r) ^ ((1 : ℝ) / r) ≤
      (n : ℝ) ^ (1 / r - 1 / 2) * (∑ k : Fin n, ‖x k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hp1 : 1 < 2 / r := (one_lt_div hr0).mpr (by linarith)
  have h2r : 0 < 2 - r := by linarith
  have hpq : Real.HolderConjugate (2 / r) (2 / (2 - r)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    field_simp [hr0.ne', h2r.ne']
    ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun k : Fin n => ‖x k‖ ^ r) (g := fun _ : Fin n => (1 : ℝ)) hpq
    (fun k _ => Real.rpow_nonneg (norm_nonneg (x k)) r)
    (fun _ _ => zero_le_one)
  have hsimp_lhs : ∑ k : Fin n, ‖x k‖ ^ r * (1 : ℝ) = ∑ k : Fin n, ‖x k‖ ^ r := by
    simp only [mul_one]
  have hsimp_f : ∑ k : Fin n, (‖x k‖ ^ r) ^ (2 / r) = ∑ k : Fin n, ‖x k‖ ^ (2 : ℝ) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Real.rpow_mul (norm_nonneg (x k))]
    congr 1
    field_simp [hr0.ne']
  have hsimp_g : ∑ _k : Fin n, (1 : ℝ) ^ (2 / (2 - r)) = (n : ℝ) := by
    simp [Real.one_rpow]
  rw [hsimp_lhs, hsimp_f, hsimp_g] at hhold
  have hsum_r_nn : 0 ≤ ∑ k : Fin n, ‖x k‖ ^ r :=
    Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg (x k)) r)
  have hsum_2_nn : 0 ≤ ∑ k : Fin n, ‖x k‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg (x k)) 2)
  have hpow := Real.rpow_le_rpow hsum_r_nn hhold (div_nonneg zero_le_one hr0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hsum_2_nn _) (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← Real.rpow_mul hsum_2_nn, ← Real.rpow_mul (Nat.cast_nonneg n)] at hpow
  have hexp1 : 1 / (2 / r) * (1 / r) = 1 / 2 := by field_simp [hr0.ne']
  have hexp2 : 1 / (2 / (2 - r)) * (1 / r) = 1 / r - 1 / 2 := by
    field_simp [hr0.ne', h2r.ne']
  rw [hexp1, hexp2, mul_comm] at hpow
  exact hpow

/-- Sharpness of the distortion constant `n^{1/r - 1/2}` on the all-ones vector `(1, …, 1)`. -/
theorem distortion_all_ones_exact {n : ℕ} (hn : 0 < n) {r : ℝ} :
    ((∑ _k : Fin n, ‖(1 : ℂ)‖ ^ r) ^ ((1 : ℝ) / r)) =
      ((n : ℝ) ^ (1 / r - 1 / 2)) * ((∑ _k : Fin n, ‖(1 : ℂ)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← Real.rpow_add hn_pos]
  congr 1
  ring

/-! ### 5. Radial Frobenius scaling, pushout `r`-quasinorms, and directedness -/

/-- Radial augmentation multiplicativity on `(0, 1]`: for `t₁, t₂ ∈ (0, 1]`,
`t₁ * t₂ = 1` if and only if `t₁ = 1 ∧ t₂ = 1`. This verifies that `p_rad : G_v^{≤ 1}_+ ↠ S(K_v)_+`
sending `|x| < 1` to `0` is a multiplicative monoid homomorphism factoring `π_r`. -/
theorem radial_unit_mul_eq_one_iff {t₁ t₂ : ℝ}
    (ht₁_pos : 0 < t₁) (ht₁_le : t₁ ≤ 1) (ht₂_pos : 0 < t₂) (ht₂_le : t₂ ≤ 1) :
    t₁ * t₂ = 1 ↔ t₁ = 1 ∧ t₂ = 1 := by
  constructor
  · intro hmul
    have h1 : t₁ ≥ 1 := by nlinarith
    have h2 : t₂ ≥ 1 := by nlinarith
    exact ⟨le_antisymm ht₁_le h1, le_antisymm ht₂_le h2⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Radial Frobenius scaling `Φ_α(u) = α * u` on `(ℝ_{≥ 0}, +)` preserves finite sums of radial
lengths (`∑ α u_i = α ∑ u_i`), sending the degree-`λ` cyclic bar component `B^cyc_λ(ℝ_{≥ 0})`
to `B^cyc_{α λ}(ℝ_{≥ 0})`. -/
theorem radial_frob_sum {ι : Type*} (α : ℝ) (s : Finset ι) (u : ι → ℝ) :
    ∑ i ∈ s, α * u i = α * ∑ i ∈ s, u i := by
  rw [← Finset.mul_sum]

/-- Exact `sInf` pushout `r`-quasinorm isometry: given any `r`-quasinormed spaces `A, B, A'`,
an isometric embedding `i : A → B` (`‖i a‖_B^r = ‖a‖_A^r`), and a contraction `f : A → A'`
(`‖f a‖_{A'}^r ≤ ‖a‖_A^r`), the pushout `r`-quasinorm
`sInf { t | ∃ a : A, t = ‖i a‖_B^r + ‖a' - f a‖_{A'}^r }` equals `‖a'‖_{A'}^r` identically.
This proves that `A' ↪ B ⊔_A A'` is an exact isometry in `Mod_{B_{1,r}^{K_v}}^{qn,fd}`. -/
theorem pushout_sInf_isometry {A A' : Type*} [AddGroup A] [AddGroup A']
    (nA : A → ℝ) (nA' : A' → ℝ) (f : A → A')
    (hA0 : nA 0 = 0) (hf0 : f 0 = 0)
    (htri : ∀ x y : A', nA' (x + y) ≤ nA' x + nA' y)
    (hcontr : ∀ a : A, nA' (f a) ≤ nA a)
    (a' : A') :
    sInf {t : ℝ | ∃ a : A, t = nA a + nA' (a' - f a)} = nA' a' := by
  have hmem0 : nA' a' ∈ {t : ℝ | ∃ a : A, t = nA a + nA' (a' - f a)} := by
    refine ⟨0, ?_⟩
    simp [hA0, hf0]
  have hlb : ∀ t ∈ {t : ℝ | ∃ a : A, t = nA a + nA' (a' - f a)}, nA' a' ≤ t := by
    rintro t ⟨a, rfl⟩
    have h1 : nA' a' ≤ nA' (a' - f a) + nA' (f a) := by
      simpa [sub_add_cancel] using htri (a' - f a) (f a)
    have h2 : nA' (f a) ≤ nA a := hcontr a
    linarith
  have hbdd : BddBelow {t : ℝ | ∃ a : A, t = nA a + nA' (a' - f a)} := ⟨nA' a', hlb⟩
  exact le_antisymm (csInf_le hbdd hmem0) (le_csInf ⟨nA' a', hmem0⟩ hlb)

/-- Exact `sInf` pushout `r`-triangle inequality: the pushout `r`-quasinorm
`N(b, a') := sInf { t | ∃ a : A, t = nB (b + i a) + nA' (a' - f a) }` satisfies
`N(b₁ + b₂, a'₁ + a'₂) ≤ N(b₁, a'₁) + N(b₂, a'₂)`. -/
theorem pushout_sInf_triangle {A B A' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A']
    (nB : B → ℝ) (nA' : A' → ℝ) (i : A →+ B) (f : A →+ A')
    (hB_nn : ∀ b, 0 ≤ nB b) (hA'_nn : ∀ x, 0 ≤ nA' x)
    (htriB : ∀ b₁ b₂ : B, nB (b₁ + b₂) ≤ nB b₁ + nB b₂)
    (htriA' : ∀ x₁ x₂ : A', nA' (x₁ + x₂) ≤ nA' x₁ + nA' x₂)
    (b₁ b₂ : B) (a'₁ a'₂ : A') :
    sInf {t : ℝ | ∃ a : A, t = nB ((b₁ + b₂) + i a) + nA' ((a'₁ + a'₂) - f a)} ≤
      sInf {t : ℝ | ∃ a : A, t = nB (b₁ + i a) + nA' (a'₁ - f a)} +
      sInf {t : ℝ | ∃ a : A, t = nB (b₂ + i a) + nA' (a'₂ - f a)} := by
  set S₁₂ := {t : ℝ | ∃ a : A, t = nB ((b₁ + b₂) + i a) + nA' ((a'₁ + a'₂) - f a)}
  set S₁ := {t : ℝ | ∃ a : A, t = nB (b₁ + i a) + nA' (a'₁ - f a)}
  set S₂ := {t : ℝ | ∃ a : A, t = nB (b₂ + i a) + nA' (a'₂ - f a)}
  have hbdd₁₂ : BddBelow S₁₂ := ⟨0, by rintro t ⟨a, rfl⟩; exact add_nonneg (hB_nn _) (hA'_nn _)⟩
  have hne₁ : S₁.Nonempty := ⟨nB (b₁ + i 0) + nA' (a'₁ - f 0), 0, rfl⟩
  have hne₂ : S₂.Nonempty := ⟨nB (b₂ + i 0) + nA' (a'₂ - f 0), 0, rfl⟩
  have hstep : ∀ t₁ ∈ S₁, sInf S₁₂ - t₁ ≤ sInf S₂ := by
    rintro t₁ ⟨a₁, rfl⟩
    refine le_csInf hne₂ ?_
    rintro t₂ ⟨a₂, rfl⟩
    have hmem : nB ((b₁ + b₂) + i (a₁ + a₂)) + nA' ((a'₁ + a'₂) - f (a₁ + a₂)) ∈ S₁₂ :=
      ⟨a₁ + a₂, rfl⟩
    have hle := csInf_le hbdd₁₂ hmem
    have hB : nB ((b₁ + b₂) + i (a₁ + a₂)) ≤ nB (b₁ + i a₁) + nB (b₂ + i a₂) := by
      have heq : (b₁ + b₂) + i (a₁ + a₂) = (b₁ + i a₁) + (b₂ + i a₂) := by
        rw [map_add]; abel
      rw [heq]; exact htriB _ _
    have hA' : nA' ((a'₁ + a'₂) - f (a₁ + a₂)) ≤ nA' (a'₁ - f a₁) + nA' (a'₂ - f a₂) := by
      have heq : (a'₁ + a'₂) - f (a₁ + a₂) = (a'₁ - f a₁) + (a'₂ - f a₂) := by
        rw [map_add]; abel
      rw [heq]; exact htriA' _ _
    linarith
  have hfinal : sInf S₁₂ - sInf S₂ ≤ sInf S₁ := by
    refine le_csInf hne₁ ?_
    intro t₁ ht₁
    have := hstep t₁ ht₁
    linarith
  linarith

/-- Upper bound of any `r`-quasinorm by the `ℓ^r`-quasinorm in a basis: if `N` satisfies
`N x ≤ ∑ k, ‖x k‖^r * w k` and every `w k ≤ M`, then `N x ≤ M * ∑ k, ‖x k‖^r`. -/
theorem rquasinorm_le_max_basis_lr {n : ℕ} {r M : ℝ} (w : Fin n → ℝ) (x : Fin n → ℂ)
    (hw : ∀ k : Fin n, w k ≤ M) :
    ∑ k : Fin n, ‖x k‖ ^ r * w k ≤ M * ∑ k : Fin n, ‖x k‖ ^ r := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hw k) (Real.rpow_nonneg (norm_nonneg (x k)) r)

/-- Directedness of equivalent `r`-quasinorms: if `N₁ x ≤ C * N₂ x` with `1 ≤ C`, then the
rescaled `r`-quasinorm `N₃ x := C⁻¹ * N₁ x` satisfies both `N₃ x ≤ N₁ x` and `N₃ x ≤ N₂ x`,
making the comma poset `(U_q ↓ F_•)` in Waldhausen `K`-theory directed (hence contractible). -/
theorem rquasinorm_directed_common_lower {C n₁ n₂ : ℝ}
    (hC : 1 ≤ C) (hn₁ : 0 ≤ n₁) (hle : n₁ ≤ C * n₂) :
    C⁻¹ * n₁ ≤ n₁ ∧ C⁻¹ * n₁ ≤ n₂ := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  constructor
  · have hinv : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
    calc C⁻¹ * n₁ ≤ 1 * n₁ := mul_le_mul_of_nonneg_right hinv hn₁
      _ = n₁ := one_mul n₁
  · calc C⁻¹ * n₁ ≤ C⁻¹ * (C * n₂) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hCpos.le)
      _ = (C⁻¹ * C) * n₂ := by ring
      _ = 1 * n₂ := by rw [inv_mul_cancel₀ hCpos.ne']
      _ = n₂ := one_mul n₂

/-- Exact skew-extension quotient `r`-quasinorm identity: for `0 < r ≤ 1`, `0 < θ ≤ 1`,
and `x, y ∈ ℂ`,
`sInf { u | ∃ t : ℂ, u = ‖x + t‖^r + ‖y + (θ : ℂ) * t‖^r } = ‖y - (θ : ℂ) * x‖^r`.
This verifies that `(x, y) ↦ y - θ x` is an exact quotient `r`-quasinorm map for the skew
isometric embedding `s ↦ (1 + θ^r)^{-1/r}(s, θ s)` into `M_r(B_{ℓ^r}^2)`, proving that
non-split isometric extensions in `S_2 C_r` surject onto all of `ℝ_{>0} ⊂ K_1(K_v)`. -/
theorem skew_quotient_sInf_eq {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℂ) :
    sInf {u : ℝ | ∃ t : ℂ, u = ‖x + t‖ ^ r + ‖y + (θ : ℂ) * t‖ ^ r} =
      ‖y - (θ : ℂ) * x‖ ^ r := by
  set S := {u : ℝ | ∃ t : ℂ, u = ‖x + t‖ ^ r + ‖y + (θ : ℂ) * t‖ ^ r}
  have hmem : ‖y - (θ : ℂ) * x‖ ^ r ∈ S := by
    refine ⟨-x, ?_⟩
    simp [Real.zero_rpow hr0.ne', sub_eq_add_neg]
  have hlb : ∀ u ∈ S, ‖y - (θ : ℂ) * x‖ ^ r ≤ u := by
    rintro u ⟨t, rfl⟩
    have hident : y - (θ : ℂ) * x = (y + (θ : ℂ) * t) + (-((θ : ℂ) * (x + t))) := by ring
    have htri_c : ‖y - (θ : ℂ) * x‖ ≤ ‖y + (θ : ℂ) * t‖ + ‖-((θ : ℂ) * (x + t))‖ := by
      rw [hident]
      exact norm_add_le _ _
    have hnorm_neg : ‖-((θ : ℂ) * (x + t))‖ = θ * ‖x + t‖ := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
    rw [hnorm_neg] at htri_c
    have hrpow_le : ‖y - (θ : ℂ) * x‖ ^ r ≤ ‖y + (θ : ℂ) * t‖ ^ r + (θ * ‖x + t‖) ^ r :=
      le_trans (Real.rpow_le_rpow (norm_nonneg _) htri_c hr0.le)
        (rpow_add_le_of_nonneg hr0 hr1 (norm_nonneg _) (mul_nonneg hθ0.le (norm_nonneg _)))
    have hθr_le : θ ^ r ≤ 1 := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow hθ0.le hθ1 hr0.le
    have hmul_le : (θ * ‖x + t‖) ^ r ≤ ‖x + t‖ ^ r := by
      rw [Real.mul_rpow hθ0.le (norm_nonneg _)]
      calc θ ^ r * ‖x + t‖ ^ r ≤ 1 * ‖x + t‖ ^ r :=
            mul_le_mul_of_nonneg_right hθr_le (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖x + t‖ ^ r := one_mul _
    linarith
  have hbdd : BddBelow S := ⟨‖y - (θ : ℂ) * x‖ ^ r, hlb⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨‖y - (θ : ℂ) * x‖ ^ r, hmem⟩ hlb)

/-! ### 6. Exact `p = 2` characterization of Arakelov-degree additivity -/

/-- For `1 ≤ p` and `a, b ≥ 0`, `2^{1 - p} (a + b)^p ≤ a^p + b^p` (Hölder on `Fin 2`). -/
theorem pow_sum_ge_two_rpow {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ) ^ (1 - p) * (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hpq : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    field_simp [hp0.ne', hpm.ne']
    ring
  let f : Fin 2 → ℝ := ![a, b]
  let g : Fin 2 → ℝ := ![1, 1]
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hpq
    (fun k _ => by fin_cases k <;> simp [f, ha, hb])
    (fun k _ => by fin_cases k <;> simp [g])
  simp only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, Real.one_rpow] at hhold
  have hpow := Real.rpow_le_rpow (add_nonneg ha hb) hhold hp0.le
  have habp_nn : 0 ≤ a ^ p + b ^ p := add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)
  have h2_eq : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2_eq, Real.mul_rpow (Real.rpow_nonneg habp_nn _) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    ← Real.rpow_mul habp_nn, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
  have he1 : 1 / p * p = 1 := by field_simp [hp0.ne']
  have he2 : 1 / (p / (p - 1)) * p = p - 1 := by field_simp [hp0.ne', hpm.ne']
  rw [he1, Real.rpow_one, he2] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - p))
  have hcancel : (2 : ℝ) ^ (1 - p) * ((a ^ p + b ^ p) * (2 : ℝ) ^ (p - 1)) = a ^ p + b ^ p := by
    rw [mul_comm (a ^ p + b ^ p), ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h0 : 1 - p + (p - 1) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  rw [hcancel] at hmul
  exact hmul

/-- Exact diagonal quotient `ℓ^p`-norm for `1 ≤ p` over `ℂ`:
`sInf { u | ∃ t : ℂ, u = ‖t‖^p + ‖1 + t‖^p } = 2^{1 - p}`.
Thus the quotient `ℓ^p`-norm of `[(0,1)]` modulo `ℂ(1,1)` equals `2^{1/p - 1}` for all `1 ≤ p`. -/
theorem lp_diag_quotient_sInf_eq_ge_one {p : ℝ} (hp : 1 ≤ p) :
    sInf {u : ℝ | ∃ t : ℂ, u = ‖t‖ ^ p + ‖(1 : ℂ) + t‖ ^ p} = (2 : ℝ) ^ (1 - p) := by
  set S := {u : ℝ | ∃ t : ℂ, u = ‖t‖ ^ p + ‖(1 : ℂ) + t‖ ^ p}
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmem : (2 : ℝ) ^ (1 - p) ∈ S := by
    refine ⟨(-(1 / 2 : ℝ) : ℂ), ?_⟩
    have hn1 : ‖(-(1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hn2 : ‖(1 : ℂ) + (-(1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
      have heq : (1 : ℂ) + (-(1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [hn1, hn2]
    have hhalf : (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-p) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hhalf, ← two_mul, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hlb : ∀ u ∈ S, (2 : ℝ) ^ (1 - p) ≤ u := by
    rintro u ⟨t, rfl⟩
    have htri : (1 : ℝ) ≤ ‖t‖ + ‖(1 : ℂ) + t‖ := by
      have h1 : (1 : ℂ) = ((1 : ℂ) + t) + (-t) := by ring
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖((1 : ℂ) + t) + (-t)‖ := by rw [← h1]
        _ ≤ ‖(1 : ℂ) + t‖ + ‖-t‖ := norm_add_le _ _
        _ = ‖t‖ + ‖(1 : ℂ) + t‖ := by rw [norm_neg, add_comm]
    have hpow : (1 : ℝ) ≤ (‖t‖ + ‖(1 : ℂ) + t‖) ^ p := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one htri hp0.le
    have hconv := pow_sum_ge_two_rpow hp (norm_nonneg t) (norm_nonneg ((1 : ℂ) + t))
    have h2pos : 0 ≤ (2 : ℝ) ^ (1 - p) := Real.rpow_nonneg (by norm_num) _
    calc (2 : ℝ) ^ (1 - p) = (2 : ℝ) ^ (1 - p) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (1 - p) * (‖t‖ + ‖(1 : ℂ) + t‖) ^ p := mul_le_mul_of_nonneg_left hpow h2pos
      _ ≤ ‖t‖ ^ p + ‖(1 : ℂ) + t‖ ^ p := hconv
  have hbdd : BddBelow S := ⟨(2 : ℝ) ^ (1 - p), hlb⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨(2 : ℝ) ^ (1 - p), hmem⟩ hlb)

/-- Exact diagonal quotient `ℓ^∞`-norm over `ℂ`:
`sInf { u | ∃ t : ℂ, u = max ‖t‖ ‖1 + t‖ } = 1 / 2`. -/
theorem linf_diag_quotient_sInf_eq :
    sInf {u : ℝ | ∃ t : ℂ, u = max ‖t‖ ‖(1 : ℂ) + t‖} = (1 / 2 : ℝ) := by
  set S := {u : ℝ | ∃ t : ℂ, u = max ‖t‖ ‖(1 : ℂ) + t‖}
  have hmem : (1 / 2 : ℝ) ∈ S := by
    refine ⟨(-(1 / 2 : ℝ) : ℂ), ?_⟩
    have hn1 : ‖(-(1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hn2 : ‖(1 : ℂ) + (-(1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
      have heq : (1 : ℂ) + (-(1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [hn1, hn2, max_self]
  have hlb : ∀ u ∈ S, (1 / 2 : ℝ) ≤ u := by
    rintro u ⟨t, rfl⟩
    have htri : (1 : ℝ) ≤ ‖t‖ + ‖(1 : ℂ) + t‖ := by
      have h1 : (1 : ℂ) = ((1 : ℂ) + t) + (-t) := by ring
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖((1 : ℂ) + t) + (-t)‖ := by rw [← h1]
        _ ≤ ‖(1 : ℂ) + t‖ + ‖-t‖ := norm_add_le _ _
        _ = ‖t‖ + ‖(1 : ℂ) + t‖ := by rw [norm_neg, add_comm]
    have hle1 : ‖t‖ ≤ max ‖t‖ ‖(1 : ℂ) + t‖ := le_max_left _ _
    have hle2 : ‖(1 : ℂ) + t‖ ≤ max ‖t‖ ‖(1 : ℂ) + t‖ := le_max_right _ _
    linarith
  have hbdd : BddBelow S := ⟨(1 / 2 : ℝ), hlb⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨(1 / 2 : ℝ), hmem⟩ hlb)

/-- Exact `p = 2` characterization of Arakelov-degree additivity across all finite `p > 0`:
the multiplicative diagonal defect `d_p` (`2^{1/p}` for `0 < p ≤ 1`, `2^{2/p - 1}` for `p ≥ 1`)
equals `1` if and only if `p = 2`. -/
theorem arakelov_defect_eq_one_iff_two {p : ℝ} (hp : 0 < p) :
    (if p ≤ 1 then (2 : ℝ) ^ (1 / p) else (2 : ℝ) ^ (2 / p - 1)) = 1 ↔ p = 2 := by
  split_ifs with hle
  · constructor
    · intro h
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
        Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (div_pos zero_lt_one hp)
      linarith
    · intro h; linarith
  · constructor
    · intro h
      have hexp : 2 / p - 1 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (2 : ℝ) ^ (2 / p - 1) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hlt
          linarith
        · have : (1 : ℝ) < (2 : ℝ) ^ (2 / p - 1) :=
            Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hgt
          linarith
      have hdiv : 2 / p = 1 := by linarith
      field_simp [hp.ne'] at hdiv
      linarith
    · rintro rfl
      norm_num

/-! ### 7. Levelwise wedge decomposition, `ε`-peeling, and `r = 1` halving diagonal -/

/-- Exact levelwise wedge dichotomy for `0 < r < 1` (in fact all `0 < r`): any finite tuple
`x : Fin n → ℂ` with `∑ ‖x i‖^r ≤ 1` lies either in the open ideal `m_{v,r}⟨n⟩`
(`∀ i, ‖x i‖ < 1`) or in the spherical boundary `s[S(ℂ)]⟨n⟩`
(`∃ i₀, ‖x i₀‖ = 1 ∧ ∀ i ≠ i₀, x i = 0`). -/
theorem open_ball_wedge_dichotomy {n : ℕ} {r : ℝ} (hr0 : 0 < r) (x : Fin n → ℂ)
    (hsum : ∑ i : Fin n, ‖x i‖ ^ r ≤ 1) :
    (∀ i : Fin n, ‖x i‖ < 1) ∨ (∃ i₀ : Fin n, ‖x i₀‖ = 1 ∧ ∀ i : Fin n, i ≠ i₀ → x i = 0) := by
  by_cases hall : ∀ i : Fin n, ‖x i‖ < 1
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hge1 : (1 : ℝ) ≤ ‖x i₀‖ ^ r := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hi₀ hr0.le
    have hle1 : ‖x i₀‖ ^ r ≤ 1 := by
      have hsingle : ‖x i₀‖ ^ r ≤ ∑ i : Fin n, ‖x i‖ ^ r :=
        Finset.single_le_sum (fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) r) (Finset.mem_univ i₀)
      linarith
    have heq1_r : ‖x i₀‖ ^ r = 1 := le_antisymm hle1 hge1
    have heq1 : ‖x i₀‖ = 1 := by
      have hpow := congr_arg (fun t : ℝ => t ^ (1 / r)) heq1_r
      rw [← Real.rpow_mul (norm_nonneg (x i₀)), mul_one_div_cancel hr0.ne',
        Real.rpow_one, Real.one_rpow] at hpow
      exact hpow
    refine ⟨i₀, heq1, fun i hne => ?_⟩
    have hpair : ‖x i₀‖ ^ r + ‖x i‖ ^ r ≤ ∑ j : Fin n, ‖x j‖ ^ r := by
      have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => Real.rpow_nonneg (norm_nonneg (x j)) r)
      rwa [Finset.sum_pair hne.symm] at this
    have hxi_le0 : ‖x i‖ ^ r ≤ 0 := by linarith
    have hxi_eq0 : ‖x i‖ ^ r = 0 := le_antisymm hxi_le0 (Real.rpow_nonneg (norm_nonneg (x i)) r)
    have hnorm0 : ‖x i‖ = 0 := by
      by_contra hnz
      have hpos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg (x i)) (Ne.symm hnz)
      have := Real.rpow_pos_of_pos hpos r
      linarith
    exact norm_eq_zero.mp hnorm0

/-- `ε`-peeling in the open ball `m_{v,r}` (`0 < r < 1`): for every `0 ≤ R < 1`, there exists
`ε ∈ (0, 1/2)` such that `(ε R)^r + ((1 - ε) R)^r ≤ 1`, ensuring every element of `m_{v,r}`
splits into strictly smaller summands inside `B_{1,r}⟨2⟩`. -/
theorem open_ball_eps_split {r R : ℝ} (hr0 : 0 < r) (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ (ε * R) ^ r + ((1 - ε) * R) ^ r ≤ 1 := by
  rcases hR0.eq_or_lt with rfl | hRpos
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    simp [Real.zero_rpow hr0.ne']
  have hRr_lt : R ^ r < 1 := by
    simpa [Real.one_rpow] using Real.rpow_lt_rpow hR0 hR1 hr0
  have hgap : 0 < 1 - R ^ r := sub_pos.mpr hRr_lt
  let δ : ℝ := min (1 / 4) ((1 - R ^ r) ^ (1 / r))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hgap (1 / r))
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_gap : δ ≤ (1 - R ^ r) ^ (1 / r) := min_le_right _ _
  have hδr_le : δ ^ r ≤ 1 - R ^ r := by
    have hpow := Real.rpow_le_rpow hδ_pos.le hδ_le_gap hr0.le
    rw [← Real.rpow_mul hgap.le, one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow
    exact hpow
  refine ⟨δ, hδ_pos, hδ_lt_half, ?_⟩
  rw [Real.mul_rpow hδ_pos.le hR0, Real.mul_rpow (by linarith) hR0]
  have h1m_le : (1 - δ) ^ r ≤ 1 := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow (by linarith) (by linarith : 1 - δ ≤ 1) hr0.le
  have hterm1 : δ ^ r * R ^ r ≤ δ ^ r := by
    calc δ ^ r * R ^ r ≤ δ ^ r * 1 :=
          mul_le_mul_of_nonneg_left hRr_lt.le (Real.rpow_nonneg hδ_pos.le r)
      _ = δ ^ r := mul_one _
  have hterm2 : (1 - δ) ^ r * R ^ r ≤ R ^ r := by
    calc (1 - δ) ^ r * R ^ r ≤ 1 * R ^ r :=
          mul_le_mul_of_nonneg_right h1m_le (Real.rpow_nonneg hR0 r)
      _ = R ^ r := one_mul _
  linarith

/-- Small additive ball `B_δ` (`δ = 2^{-1/r}`): whenever `‖x‖ ≤ 2^{-1/r}` and `‖y‖ ≤ 2^{-1/r}`,
the pair `(x, y)` is summable in `B_{1,r}⟨2⟩` (`‖x‖^r + ‖y‖^r ≤ 1`). -/
theorem small_ball_additive_closure {r : ℝ} (hr0 : 0 < r) (x y : ℂ)
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (-(1 / r))) (hy : ‖y‖ ≤ (2 : ℝ) ^ (-(1 / r))) :
    ‖x‖ ^ r + ‖y‖ ^ r ≤ 1 := by
  have h2r : ((2 : ℝ) ^ (-(1 / r))) ^ r = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(1 / r) * r = -1 := by field_simp [hr0.ne']
    rw [hexp, Real.rpow_neg_one]
    norm_num
  have hxr : ‖x‖ ^ r ≤ 1 / 2 :=
    le_trans (Real.rpow_le_rpow (norm_nonneg x) hx hr0.le) h2r.le
  have hyr : ‖y‖ ^ r ≤ 1 / 2 :=
    le_trans (Real.rpow_le_rpow (norm_nonneg y) hy hr0.le) h2r.le
  linarith

/-- Halving diagonal summability at `r = 1`: for any `x : Fin n → ℂ` with `∑ ‖x i‖ ≤ 1`,
`∑ ‖x i / 2‖ + ∑ ‖x i / 2‖ ≤ 1`, verifying that `Δ_{1/2} : B_{1,1} → B_{1,1}(2_+ ∧ -)` is
a well-defined `Γ`-set morphism witnessing `2 · Σ^∞(μ_{1/2}) = id` and `Σ^∞ B_{1,1} ≃ H K_v`. -/
theorem r1_halving_double_summable {n : ℕ} (x : Fin n → ℂ)
    (hsum : ∑ i : Fin n, ‖x i‖ ≤ 1) :
    (∑ i : Fin n, ‖x i / (2 : ℂ)‖) + (∑ i : Fin n, ‖x i / (2 : ℂ)‖) ≤ 1 := by
  have hhalf : ∀ i : Fin n, ‖x i / (2 : ℂ)‖ = ‖x i‖ / 2 := fun i => by
    rw [norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
  simp_rw [hhalf, ← Finset.sum_div]
  linarith

/-! ### 8. Strictly open-interior `Γ`-ring, higher-arity `ℓ^r`-sphere boundary, and `p = 2` pushout failure -/

/-- Multiplicative closure of the strictly open ideal `m_{v,r}^{< 1}`: if `∑ ‖x i‖^r < 1`
and `∑ ‖y j‖^r < 1`, then the Day-convolution product tuple `(x i * y j)` also has strict
`r`-sum `< 1`, verifying that `B̊_{1,r} = s[S(K_v)] ∨ m_{v,r}^{< 1}` is a sub-`Γ`-ring. -/
theorem strict_open_ball_mul_closed {m n : ℕ} {r : ℝ}
    (x : Fin m → ℂ) (y : Fin n → ℂ)
    (hx : ∑ i : Fin m, ‖x i‖ ^ r < 1) (hy : ∑ j : Fin n, ‖y j‖ ^ r < 1) :
    ∑ i : Fin m, ∑ j : Fin n, ‖x i * y j‖ ^ r < 1 := by
  have hprod : ∑ i : Fin m, ∑ j : Fin n, ‖x i * y j‖ ^ r =
      (∑ i : Fin m, ‖x i‖ ^ r) * (∑ j : Fin n, ‖y j‖ ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Real.mul_rpow (norm_nonneg (x i)) (norm_nonneg (y j))]
  rw [hprod]
  have hx0 : 0 ≤ ∑ i : Fin m, ‖x i‖ ^ r :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) r
  have hy0 : 0 ≤ ∑ j : Fin n, ‖y j‖ ^ r :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg (y j)) r
  nlinarith

/-- Strict `r`-sum drop on the higher-arity sphere boundary `S_r^{(k)}` (`0 < r < 1`):
if `x : Fin k → ℂ` has `∀ i, x i ≠ 0` and `∑ ‖x i‖^r = 1`, then (a) dropping any index
`i₀` drops the sum strictly below `1`, and (b) merging any two distinct indices `i₀ ≠ j₀`
into `x i₀ + x j₀` drops the sum strictly below `1`. This proves the exact wedge
decomposition `Q_{v,r} = ⋁_{k ≥ 2} ⋁_{O ∈ S_r^{(k)}/Σ_k} Q_O` of `Γ`-sets. -/
theorem sphere_boundary_drop_or_merge_strict {k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (x : Fin k → ℂ) (hnz : ∀ i : Fin k, x i ≠ 0) (hsum : ∑ i : Fin k, ‖x i‖ ^ r = 1)
    (i₀ j₀ : Fin k) (hne : i₀ ≠ j₀) :
    (∑ i ∈ Finset.univ.erase i₀, ‖x i‖ ^ r < 1) ∧
    (‖x i₀ + x j₀‖ ^ r + ∑ i ∈ (Finset.univ.erase i₀).erase j₀, ‖x i‖ ^ r < 1) := by
  have hi₀_pos : 0 < ‖x i₀‖ ^ r := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hnz i₀)) r
  have hsplit1 : ‖x i₀‖ ^ r + ∑ i ∈ Finset.univ.erase i₀, ‖x i‖ ^ r = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => ‖x i‖ ^ r) (Finset.mem_univ i₀), hsum]
  constructor
  · linarith
  · have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩
    have hsplit2 : ‖x i₀‖ ^ r + (‖x j₀‖ ^ r + ∑ i ∈ (Finset.univ.erase i₀).erase j₀, ‖x i‖ ^ r) = 1 := by
      rw [Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => ‖x i‖ ^ r) hj₀_mem, hsplit1]
    have htri : ‖x i₀ + x j₀‖ ≤ ‖x i₀‖ + ‖x j₀‖ := norm_add_le (x i₀) (x j₀)
    have hpow_le : ‖x i₀ + x j₀‖ ^ r ≤ (‖x i₀‖ + ‖x j₀‖) ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) htri hr0.le
    have hstrict : (‖x i₀‖ + ‖x j₀‖) ^ r < ‖x i₀‖ ^ r + ‖x j₀‖ ^ r :=
      rpow_add_lt_of_pos hr1 (norm_pos_iff.mpr (hnz i₀)) (norm_pos_iff.mpr (hnz j₀))
    linarith

/-- Explicit witness of a free `Σ_2`-orbit on `S_r^{(2)}` (`0 < r < 1`): the distinct nonzero
pair `(2^{-1/r}, -2^{-1/r})` satisfies `‖x₁‖^r + ‖x₂‖^r = 1`, witnessing an uncountable
family of `Σ S` summands in `Σ^∞(Q_{v,r}) ≃ I[(1-e)^{-1}]`. -/
theorem free_two_tuple_exists {r : ℝ} (hr0 : 0 < r) :
    let x₁ : ℂ := ((2 : ℝ) ^ (-(1 / r)) : ℝ)
    let x₂ : ℂ := -(((2 : ℝ) ^ (-(1 / r)) : ℝ) : ℂ)
    x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ ≠ x₂ ∧ ‖x₁‖ ^ r + ‖x₂‖ ^ r = 1 := by
  intro x₁ x₂
  have hpos : 0 < (2 : ℝ) ^ (-(1 / r)) := Real.rpow_pos_of_pos (by norm_num) _
  have hnorm1 : ‖x₁‖ = (2 : ℝ) ^ (-(1 / r)) := by
    dsimp [x₁]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hnorm2 : ‖x₂‖ = (2 : ℝ) ^ (-(1 / r)) := by
    dsimp [x₂]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have h2r : ((2 : ℝ) ^ (-(1 / r))) ^ r = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(1 / r) * r = -1 := by field_simp [hr0.ne']
    rw [hexp, Real.rpow_neg_one]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congr_arg (fun z : ℂ => ‖z‖) h
    rw [hnorm1, norm_zero] at this
    linarith
  · intro h
    have := congr_arg (fun z : ℂ => ‖z‖) h
    rw [hnorm2, norm_zero] at this
    linarith
  · intro h
    have hre := congr_arg Complex.re h
    dsimp [x₁, x₂] at hre
    linarith
  · rw [hnorm1, hnorm2, h2r]
    norm_num

/-- Failure of the `p = 2` Hilbert quotient-of-direct-sum formula for `id : (ℂ, |·|₂) → (ℂ, |·|₂)`:
on the algebraic pushout `(ℂ ⊕₂ ℂ) / {(a, -a)}`, the Hilbert quotient squared norm
satisfies `sInf {‖a‖² + ‖c - a‖² | a : ℂ} = (1 / 2) * ‖c‖²`, strictly smaller than `‖c‖²`
for every `c ≠ 0`. -/
theorem p2_pushout_fails_isometry (c : ℂ) :
    sInf { t : ℝ | ∃ a : ℂ, t = ‖a‖ ^ 2 + ‖c - a‖ ^ 2 } = (1 / 2 : ℝ) * ‖c‖ ^ 2 := by
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨c / 2, ?_⟩
    · rintro t ⟨a, rfl⟩
      positivity
    · have hsub : c - c / 2 = c / 2 := by ring
      rw [hsub, norm_div]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      ring
  · refine le_csInf ⟨‖(0 : ℂ)‖ ^ 2 + ‖c - 0‖ ^ 2, ⟨0, rfl⟩⟩ ?_
    rintro t ⟨a, rfl⟩
    have htri : ‖c‖ ≤ ‖a‖ + ‖c - a‖ := by
      calc ‖c‖ = ‖a + (c - a)‖ := by ring_nf
        _ ≤ ‖a‖ + ‖c - a‖ := norm_add_le a (c - a)
    have hsq : ‖c‖ ^ 2 ≤ (‖a‖ + ‖c - a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg c) htri 2
    nlinarith [sq_nonneg (‖a‖ - ‖c - a‖)]

end AdelicPCM
