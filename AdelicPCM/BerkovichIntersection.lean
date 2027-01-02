import Mathlib
import FermionCrossing.PrismaticQ

/-!
# Berkovich-Arakelov Tensor Intersection & Cohomology — Core Lean 4 Formalization

Machine-verified proofs of the core theorems of the Berkovich-Arakelov Tensor Intersection
and `O_ζ` Cohomology framework (zero `sorry`, standard axioms only):

1. **Metric-Tree Dirichlet Pairing & Unconditional Hodge Index Theorem**
   (`treePair_symm`, `tree_hodge_index_nonpos`, `tree_hodge_index_eq_zero_iff`,
   `tree_dirichlet_cauchy_schwarz`):
   exact symmetry, non-positivity, strict equality characterization, and Cauchy--Schwarz
   on any finite Berkovich metric tree `Γ`.
2. **`Tor₁^{O_ζ}` Continuous Torsion Loss & `R3` Smith Section Exact Laplace Duality**
   (`torsionLoss_nonneg`, `torsionLoss_mono`, `torsionLoss_concave`,
   `torsionLoss_slope_antitone`, `min_laplace_exact`, `smith_tor1_laplace_duality`):
   concavity of `L(t) = ∑ min(t, e_i)` and exact Laplace identity linking `L_p(t)` to the
   `R3` `p`-adic Smith section `φ_{p,α}^{tor} = ∑ p^{-α e_i}`.
3. **Exact Adelic Jordan-Angle Product Formula** (`adelic_jordan_product_identity`,
   `adelic_jordan_excess_nonneg`):
   exact decomposition of `h(U) + h(V) - h(U ∩ V) - h(sat(U + V))` into the finite-prime
   Fitting-length sum `∑ (log p) v_p(idx)` plus the archimedean Jordan-angle excess
   `∑ log(1 / sin θ_i)`.
4. **Prismatic `q`-Fermion vs. `q`-Boson Collision Dichotomy on `D_Berk`**
   (`prismatic_fermion_unit_mod_qInt`, `prismatic_boson_zero_mod_qInt`):
   directly importing `FermionCrossing.PrismaticQ`, proves that `det G_{k,≤2E}(q)` is a unit
   in every quotient ring where `q` is invertible (including `R ⧸ ([p]_q)`), whereas
   `det B_n(q)` vanishes modulo `[p]_q` for every `1 ≤ p ≤ n`.
5. **Relative-Law CAT(0) Filtration Pairing Cauchy--Schwarz** (`relLaw_cauchy_schwarz`).
-/

namespace BerkovichIntersection

open scoped BigOperators
open MeasureTheory

/-! ## Section 1: Metric-Tree Dirichlet Pairing & Unconditional Hodge Index Theorem -/

/-- The local Berkovich-Arakelov metric-tree intersection pairing
`(T · S) = d₁ u₂(G) + d₂ u₁(G) - ∑_{e ∈ E} ∫_0^{L e} g₁(e, s) g₂(e, s) ds`,
where `gᵢ(e, ·)` is the derivative of the normalized potential `ũᵢ` along edge `e`. -/
noncomputable def treePair {ι : Type*} (d1 d2 u1G u2G : ℝ)
    (E : Finset ι) (L : ι → ℝ) (g1 g2 : ι → ℝ → ℝ) : ℝ :=
  d1 * u2G + d2 * u1G - ∑ e ∈ E, ∫ s in (0 : ℝ)..L e, g1 e s * g2 e s

/-- **Theorem 1A (Exact Symmetry of the Berkovich Tree Intersection Pairing).** -/
theorem treePair_symm {ι : Type*} (d1 d2 u1G u2G : ℝ)
    (E : Finset ι) (L : ι → ℝ) (g1 g2 : ι → ℝ → ℝ) :
    treePair d1 d2 u1G u2G E L g1 g2 = treePair d2 d1 u2G u1G E L g2 g1 := by
  unfold treePair
  have hsum : (∑ e ∈ E, ∫ s in (0 : ℝ)..L e, g1 e s * g2 e s) =
      ∑ e ∈ E, ∫ s in (0 : ℝ)..L e, g2 e s * g1 e s := by
    refine Finset.sum_congr rfl fun e _ => ?_
    refine intervalIntegral.integral_congr fun s _ => mul_comm _ _
  rw [hsum]
  ring

/-- **Theorem 1B (Unconditional Metric-Tree Hodge Index Inequality).**
For equal asymptotic degree (`d = 0` for the difference `u₁ - u₂`), the self-intersection
`((u₁ - u₂) · (u₁ - u₂)) = - ∑_{e ∈ E} ∫_0^{L e} (g₁(e,s) - g₂(e,s))² ds` is non-positive. -/
theorem tree_hodge_index_nonpos {ι : Type*} (E : Finset ι) (L : ι → ℝ)
    (hL : ∀ e ∈ E, 0 ≤ L e) (g1 g2 : ι → ℝ → ℝ) :
    treePair 0 0 0 0 E L (fun e s => g1 e s - g2 e s) (fun e s => g1 e s - g2 e s) ≤ 0 := by
  unfold treePair
  simp only [zero_mul, add_zero, zero_sub, neg_nonpos]
  refine Finset.sum_nonneg fun e he => ?_
  refine intervalIntegral.integral_nonneg (hL e he) fun s _ => ?_
  exact mul_self_nonneg _

/-- **Theorem 1C (Strict Equality Characterization in the Tree Hodge Index Theorem).**
If `g₁(e, ·)` and `g₂(e, ·)` are continuous on `[0, L e]` with `0 < L e`, then
`((u₁ - u₂) · (u₁ - u₂)) = 0` if and only if `g₁(e, s) = g₂(e, s)` on every edge `e ∈ E`
(i.e. `u₁ - u₂` is locally constant on the tree). -/
theorem tree_hodge_index_eq_zero_iff {ι : Type*} (E : Finset ι) (L : ι → ℝ)
    (hL : ∀ e ∈ E, 0 < L e) (g1 g2 : ι → ℝ → ℝ)
    (hcont : ∀ e ∈ E, ContinuousOn (fun s => g1 e s - g2 e s) (Set.Icc 0 (L e))) :
    treePair 0 0 0 0 E L (fun e s => g1 e s - g2 e s) (fun e s => g1 e s - g2 e s) = 0 ↔
    ∀ e ∈ E, ∀ s ∈ Set.Icc (0 : ℝ) (L e), g1 e s = g2 e s := by
  unfold treePair
  simp only [zero_mul, add_zero, zero_sub, neg_eq_zero]
  have hnonneg : ∀ e ∈ E, 0 ≤ ∫ s in (0 : ℝ)..L e, (g1 e s - g2 e s) * (g1 e s - g2 e s) :=
    fun e he => intervalIntegral.integral_nonneg (hL e he).le fun s _ => mul_self_nonneg _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h e he s hs
    have hint0 : ∫ t in (0 : ℝ)..L e, (g1 e t - g2 e t) ^ 2 = 0 := by
      simpa only [sq] using h e he
    have hcont_sq : ContinuousOn (fun t => (g1 e t - g2 e t) ^ 2) (Set.Icc 0 (L e)) :=
      (hcont e he).pow 2
    have hzero_sq : (g1 e s - g2 e s) ^ 2 = 0 := by
      have h_sub_Icc : ∀ {x y : ℝ}, 0 ≤ x → y ≤ L e → Set.Icc x y ⊆ Set.Icc 0 (L e) :=
        fun hx hy _ ht => ⟨le_trans hx ht.1, le_trans ht.2 hy⟩
      by_contra hne
      have hpos : 0 < (g1 e s - g2 e s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hcont_at : ContinuousWithinAt (fun t => (g1 e t - g2 e t) ^ 2) (Set.Icc 0 (L e)) s :=
        hcont_sq s hs
      rw [Metric.continuousWithinAt_iff] at hcont_at
      obtain ⟨δ, hδpos, hδ⟩ := hcont_at ((g1 e s - g2 e s) ^ 2 / 2) (half_pos hpos)
      -- Find a nonempty open subinterval inside Icc 0 (L e) ∩ ball s δ
      set a := max (0 : ℝ) (s - δ / 2)
      set b := min (L e) (s + δ / 2)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨hL e he, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
      have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) (L e) := fun t ht =>
        ⟨le_trans (le_max_left _ _) ht.1.le, le_trans ht.2 (min_le_left _ _)⟩
      have hgt : ∀ t ∈ Set.Ioc a b, (g1 e s - g2 e s) ^ 2 / 2 < (g1 e t - g2 e t) ^ 2 := by
        intro t ht
        have hdist : dist t s < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : s - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          have h2 : t ≤ s + δ / 2 := le_trans ht.2 (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hclose := hδ (hsub ht) hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      have hpos_int : 0 < ∫ t in a..b, (g1 e t - g2 e t) ^ 2 := by
        have hconst_int : 0 < ∫ _t in a..b, (g1 e s - g2 e s) ^ 2 / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_pos (sub_pos.mpr hab) (half_pos hpos)
        have hle_int : ∫ _t in a..b, (g1 e s - g2 e s) ^ 2 / 2 ≤
            ∫ t in a..b, (g1 e t - g2 e t) ^ 2 := by
          refine intervalIntegral.integral_mono_on hab.le
            intervalIntegrable_const
            ((hcont_sq.mono (h_sub_Icc (le_max_left _ _) (min_le_left _ _))).intervalIntegrable_of_Icc hab.le)
            fun t ht => ?_
          by_cases hta : t = a
          · subst hta
            have hdist : dist a s < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [le_max_right (0 : ℝ) (s - δ / 2)],
                by linarith [max_le hs.1 (show s - δ / 2 ≤ s by linarith)]⟩
            have hclose := hδ ⟨le_max_left _ _, le_trans hab.le (min_le_left _ _)⟩ hdist
            rw [Real.dist_eq] at hclose
            linarith [(abs_lt.mp hclose).1]
          · exact (hgt t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩).le
        linarith
      -- Compare ∫_a^b ≤ ∫_0^{L e} = 0
      have hsplit1 : ∫ t in (0 : ℝ)..L e, (g1 e t - g2 e t) ^ 2 =
          (∫ t in (0 : ℝ)..a, (g1 e t - g2 e t) ^ 2) +
          (∫ t in a..L e, (g1 e t - g2 e t) ^ 2) := by
        symm
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hcont_sq.mono (h_sub_Icc le_rfl (le_trans hab.le (min_le_left _ _)))).intervalIntegrable_of_Icc (le_max_left _ _))
          ((hcont_sq.mono (h_sub_Icc (le_max_left _ _) le_rfl)).intervalIntegrable_of_Icc (le_trans hab.le (min_le_left _ _)))
      have hsplit2 : ∫ t in a..L e, (g1 e t - g2 e t) ^ 2 =
          (∫ t in a..b, (g1 e t - g2 e t) ^ 2) +
          (∫ t in b..L e, (g1 e t - g2 e t) ^ 2) := by
        symm
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hcont_sq.mono (h_sub_Icc (le_max_left _ _) (min_le_left _ _))).intervalIntegrable_of_Icc hab.le)
          ((hcont_sq.mono (h_sub_Icc (le_trans (le_max_left _ _) hab.le) le_rfl)).intervalIntegrable_of_Icc (min_le_left _ _))
      have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..a, (g1 e t - g2 e t) ^ 2 :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun t _ => sq_nonneg _
      have hnn2 : 0 ≤ ∫ t in b..L e, (g1 e t - g2 e t) ^ 2 :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun t _ => sq_nonneg _
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)
  · intro h e he
    have hcongr : ∫ s in (0 : ℝ)..L e, (g1 e s - g2 e s) * (g1 e s - g2 e s) =
        ∫ _s in (0 : ℝ)..L e, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (hL e he).le] at hs
      rw [h e he s hs, sub_self, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]

/-- **Theorem 1D (Tree Dirichlet Energy Cauchy--Schwarz Inequality).** -/
theorem tree_dirichlet_cauchy_schwarz {ι : Type*} (E : Finset ι) (L : ι → ℝ)
    (hL : ∀ e ∈ E, 0 ≤ L e) (g1 g2 : ι → ℝ → ℝ)
    (h1 : ∀ e ∈ E, IntervalIntegrable (fun s => (g1 e s) ^ 2) volume 0 (L e))
    (h2 : ∀ e ∈ E, IntervalIntegrable (fun s => (g2 e s) ^ 2) volume 0 (L e))
    (h12 : ∀ e ∈ E, IntervalIntegrable (fun s => g1 e s * g2 e s) volume 0 (L e)) :
    (∑ e ∈ E, ∫ s in (0 : ℝ)..L e, g1 e s * g2 e s) ^ 2 ≤
    (∑ e ∈ E, ∫ s in (0 : ℝ)..L e, (g1 e s) ^ 2) *
    (∑ e ∈ E, ∫ s in (0 : ℝ)..L e, (g2 e s) ^ 2) := by
  set A := ∑ e ∈ E, ∫ s in (0 : ℝ)..L e, (g1 e s) ^ 2
  set B := ∑ e ∈ E, ∫ s in (0 : ℝ)..L e, g1 e s * g2 e s
  set C := ∑ e ∈ E, ∫ s in (0 : ℝ)..L e, (g2 e s) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hsum_eq : A * t ^ 2 + 2 * B * t + C =
        ∑ e ∈ E, ∫ s in (0 : ℝ)..L e, (t * g1 e s + g2 e s) ^ 2 := by
      have hterm : ∀ e ∈ E,
          (∫ s in (0 : ℝ)..L e, (t * g1 e s + g2 e s) ^ 2) =
          t ^ 2 * (∫ s in (0 : ℝ)..L e, (g1 e s) ^ 2) +
          2 * t * (∫ s in (0 : ℝ)..L e, g1 e s * g2 e s) +
          (∫ s in (0 : ℝ)..L e, (g2 e s) ^ 2) := by
        intro e he
        have hexp : ∀ s, (t * g1 e s + g2 e s) ^ 2 =
            (t ^ 2 * (g1 e s) ^ 2 + 2 * t * (g1 e s * g2 e s)) + (g2 e s) ^ 2 := by
          intro s; ring
        simp_rw [hexp]
        rw [intervalIntegral.integral_add
            (((h1 e he).const_mul (t ^ 2)).add ((h12 e he).const_mul (2 * t)))
            (h2 e he),
          intervalIntegral.integral_add
            ((h1 e he).const_mul (t ^ 2))
            ((h12 e he).const_mul (2 * t)),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [A, B, C]
      ring
    rw [hsum_eq]
    refine Finset.sum_nonneg fun e he => ?_
    exact intervalIntegral.integral_nonneg (hL e he) fun s _ => sq_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun e he =>
    intervalIntegral.integral_nonneg (hL e he) fun s _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [hA0] at hq
      have h2B : (2 : ℝ) * B ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp [h2B]; ring
      linarith
    simp [hA0, hB0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp] at hq
    have hnum : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp hq).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hApos))
    linarith

/-! ## Section 2: `Tor₁^{O_ζ}` Continuous Torsion Loss & `R3` Smith Section Exact Laplace Duality -/

/-- Continuous-depth `Tor₁^{O_ζ}` Fitting-length torsion loss `L(t) = ∑_i min(t, e_i)`. -/
def torsionLoss {k : ℕ} (e : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin k, min t (e i)

theorem torsionLoss_nonneg {k : ℕ} {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ torsionLoss e t :=
  Finset.sum_nonneg fun i _ => le_min ht (he i)

theorem torsionLoss_mono {k : ℕ} (e : Fin k → ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    torsionLoss e t₁ ≤ torsionLoss e t₂ :=
  Finset.sum_le_sum fun i _ => min_le_min_right (e i) h

/-- **Theorem 2A (Concavity of Continuous-Depth `Tor₁^{O_ζ}` Torsion Loss).** -/
theorem torsionLoss_concave {k : ℕ} (e : Fin k → ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (torsionLoss e) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [torsionLoss, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : a * min x (e i) + b * min y (e i) ≤ a * x + b * y :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  have h2 : a * min x (e i) + b * min y (e i) ≤ e i := by
    have := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x (e i)) ha)
      (mul_le_mul_of_nonneg_left (min_le_right y (e i)) hb)
    have hsum : a * e i + b * e i = e i := by rw [← add_mul, hab, one_mul]
    linarith
  exact le_min h1 h2

/-- **Corollary 2B (Slope Monotonicity `L(t)/t` Antitone on `(0, ∞)`).** -/
theorem torsionLoss_slope_antitone {k : ℕ} {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    torsionLoss e t₂ / t₂ ≤ torsionLoss e t₁ / t₁ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  simp only [torsionLoss, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_le_div_iff₀ ht₂ ht₁]
  by_cases h : t₁ ≤ e i
  · rw [min_eq_left h]
    calc min t₂ (e i) * t₁ ≤ t₂ * t₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) ht₁.le
      _ = t₁ * t₂ := mul_comm _ _
  · push Not at h
    rw [min_eq_right h.le, min_eq_right (le_trans h.le h12)]
    exact mul_le_mul_of_nonneg_left h12 (he i)

/-- **Lemma 2C (Exact Laplace Transform of `min(t, e)`).**
For every `λ > 0` and `e ≥ 0`,
`λ² ∫_{t ∈ (0, ∞)} exp(-λ t) min(t, e) dt = 1 - exp(-λ e)`. -/
theorem min_laplace_exact {lam e : ℝ} (hlam : 0 < lam) (he : 0 ≤ e) :
    lam ^ 2 * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * min t e) =
    1 - Real.exp (-lam * e) := by
  -- Split Ioi 0 = Ioc 0 e ∪ Ioi e
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 e ∪ Set.Ioi e :=
    (Set.Ioc_union_Ioi_eq_Ioi he).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) e) (Set.Ioi e) := Set.Ioc_disjoint_Ioi_same
  -- Integrability on Ioc 0 e
  have hint1 : IntegrableOn (fun t => Real.exp (-lam * t) * min t e) (Set.Ioc 0 e) volume := by
    have hcont : Continuous (fun t => Real.exp (-lam * t) * min t e) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_id.min continuous_const)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  -- Integrability on Ioi e
  have hint_exp_Ioi : IntegrableOn (fun t => Real.exp (-lam * t)) (Set.Ioi e) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) e
  have hint2 : IntegrableOn (fun t => Real.exp (-lam * t) * min t e) (Set.Ioi e) volume :=
    IntegrableOn.congr_fun (hint_exp_Ioi.mul_const e)
      (fun t ht => by rw [min_eq_right (le_of_lt ht)]) measurableSet_Ioi
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  -- Evaluate part 1: ∫_{0..e} exp(-lam * t) * t dt
  have hpart1 : (∫ t in Set.Ioc (0 : ℝ) e, Real.exp (-lam * t) * min t e) =
      (1 - (1 + lam * e) * Real.exp (-lam * e)) / lam ^ 2 := by
    have hcongr : (∫ t in Set.Ioc (0 : ℝ) e, Real.exp (-lam * t) * min t e) =
        ∫ t in (0 : ℝ)..e, Real.exp (-lam * t) * t := by
      rw [intervalIntegral.integral_of_le he]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [min_eq_left ht.2]
    rw [hcongr]
    let F : ℝ → ℝ := fun t => -(1 + lam * t) * Real.exp (-lam * t) / lam ^ 2
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) e,
        HasDerivAt F (Real.exp (-lam * t) * t) t := by
      intro t _
      have h1 : HasDerivAt (fun x => -(1 + lam * x)) (-lam) t := by
        have h := (((hasDerivAt_id t).const_mul lam).const_add (1 : ℝ)).neg
        convert h using 1
        · ext x; simp
        · ring
      have h2 : HasDerivAt (fun x => Real.exp (-lam * x))
          (Real.exp (-lam * t) * (-lam)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
      have h3 := (h1.mul h2).div_const (lam ^ 2)
      convert h3 using 1
      field_simp [hlam.ne']
      ring
    have hcont : ContinuousOn (fun t => Real.exp (-lam * t) * t) (Set.uIcc (0 : ℝ) e) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_id).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [F, mul_zero, Real.exp_zero, add_zero, mul_one]
    ring
  -- Evaluate part 2: ∫_{t > e} exp(-lam * t) * e dt = e * exp(-lam * e) / lam
  have hpart2 : (∫ t in Set.Ioi e, Real.exp (-lam * t) * min t e) =
      e * Real.exp (-lam * e) / lam := by
    have hcongr : (∫ t in Set.Ioi e, Real.exp (-lam * t) * min t e) =
        (∫ t in Set.Ioi e, Real.exp (-lam * t)) * e := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [min_eq_right (le_of_lt ht)]
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) e]
    field_simp [hlam.ne']
  rw [hpart1, hpart2]
  field_simp [hlam.ne']
  ring

/-- **Theorem 2D (Exact `R3` `p`-Adic Smith Section ↔ `Tor₁^{O_ζ}` Laplace Duality).**
For any prime base `p > 1`, temperature `α > 0`, and elementary divisor exponents `e : Fin k → ℝ`
(`e i ≥ 0`), the `R3` `p`-adic Smith torsion section `∑ p^{-α e_i}` is the exact Laplace dual
of the continuous-depth `Tor₁^{O_ζ}` torsion loss `L(t) = ∑ min(t, e_i)`:
`k - (α log p)² ∫_{0}^∞ p^{-α t} L(t) dt = ∑_i p^{-α e_i}`. -/
theorem smith_tor1_laplace_duality {k : ℕ} {p α : ℝ} (hp : 1 < p) (hα : 0 < α)
    {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) :
    (k : ℝ) - (α * Real.log p) ^ 2 *
      (∫ t in Set.Ioi (0 : ℝ), p ^ (-α * t) * torsionLoss e t) =
    ∑ i : Fin k, p ^ (-α * e i) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hlogp : 0 < Real.log p := Real.log_pos hp
  set lam : ℝ := α * Real.log p
  have hlam : 0 < lam := mul_pos hα hlogp
  have hpow_eq : ∀ x : ℝ, p ^ (-α * x) = Real.exp (-lam * x) := by
    intro x
    rw [Real.rpow_def_of_pos hp_pos]
    congr 1
    simp only [lam]
    ring
  have hterm_int : ∀ i : Fin k,
      IntegrableOn (fun t => Real.exp (-lam * t) * min t (e i)) (Set.Ioi 0) volume := by
    intro i
    rw [(Set.Ioc_union_Ioi_eq_Ioi (he i)).symm]
    refine IntegrableOn.union ?_ ?_
    · have hcont : Continuous (fun t => Real.exp (-lam * t) * min t (e i)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_id.min continuous_const)
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) (e i)).mul_const (e i))
        (fun t ht => by rw [min_eq_right (le_of_lt ht)]) measurableSet_Ioi
  have hfun_eq : (fun t => p ^ (-α * t) * torsionLoss e t) =
      fun t => ∑ i : Fin k, Real.exp (-lam * t) * min t (e i) := by
    ext t
    simp only [torsionLoss, hpow_eq, Finset.mul_sum]
  have hint_sum : ∀ (S : Finset (Fin k)),
      IntegrableOn (fun t => ∑ i ∈ S, Real.exp (-lam * t) * min t (e i)) (Set.Ioi (0 : ℝ)) volume := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm_int a).add ih
  have hsum_int : ∀ (S : Finset (Fin k)),
      (∫ t in Set.Ioi (0 : ℝ), ∑ i ∈ S, Real.exp (-lam * t) * min t (e i)) =
      ∑ i ∈ S, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * min t (e i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hterm_int a) (hint_sum s), ih]
  rw [hfun_eq, hsum_int Finset.univ, Finset.mul_sum]
  have hsum_eval : (∑ i : Fin k, lam ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * min t (e i)) =
      ∑ i : Fin k, (1 - p ^ (-α * e i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [min_laplace_exact hlam (he i), hpow_eq (e i)]
  rw [hsum_eval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

/-! ## Section 3: Exact Adelic Jordan-Angle Sublattice Intersection Identity -/

/-- **Theorem 3A (Exact Adelic Jordan-Angle Product Formula for Sublattice Intersections).**
Given positive covolumes `cU, cV, cW, cSat > 0`, torsion index `idx ≥ 1`, and Jordan principal
angles `θ : Fin m → ℝ` (`0 < sin (θ i) ≤ 1`) satisfying the Euclidean Gram covolume identity
`cW * cSat * idx = cU * cV * ∏ i, sin (θ i)`, the Arakelov height defect equals the exact
sum of finite-prime Fitting lengths plus the archimedean Jordan-angle excess:
`log cU + log cV - log cW - log cSat = ∑_{p | idx} (log p) v_p(idx) + ∑_i log(1 / sin θ_i)`. -/
theorem adelic_jordan_product_identity {m : ℕ}
    {cU cV cW cSat : ℝ} (hcU : 0 < cU) (hcV : 0 < cV) (hcW : 0 < cW) (hcSat : 0 < cSat)
    {idx : ℕ} (hidx : idx ≠ 0) {θ : Fin m → ℝ} (hsin_pos : ∀ i, 0 < Real.sin (θ i))
    (hgram : cW * cSat * (idx : ℝ) = cU * cV * ∏ i : Fin m, Real.sin (θ i)) :
    Real.log cU + Real.log cV - Real.log cW - Real.log cSat =
    (∑ p ∈ idx.primeFactors, (idx.factorization p : ℝ) * Real.log (p : ℝ)) +
    ∑ i : Fin m, Real.log (1 / Real.sin (θ i)) := by
  have hidx_pos : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hidx)
  have hprod_pos : 0 < ∏ i : Fin m, Real.sin (θ i) := Finset.prod_pos fun i _ => hsin_pos i
  -- Take log of hgram
  have hlog := congrArg Real.log hgram
  rw [Real.log_mul (mul_pos hcW hcSat).ne' hidx_pos.ne',
      Real.log_mul hcW.ne' hcSat.ne',
      Real.log_mul (mul_pos hcU hcV).ne' hprod_pos.ne',
      Real.log_mul hcU.ne' hcV.ne',
      Real.log_prod (fun i _ => (hsin_pos i).ne')] at hlog
  -- Prime factorization of log idx
  have hidx_fac : (idx : ℝ) = ∏ p ∈ idx.primeFactors, ((p : ℝ) ^ (idx.factorization p)) := by
    have hnat : idx = ∏ p ∈ idx.primeFactors, p ^ (idx.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hidx
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    conv_lhs => rw [hnat]
    push_cast
    rfl
  have hlog_idx : Real.log (idx : ℝ) =
      ∑ p ∈ idx.primeFactors, (idx.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [hidx_fac, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (idx.factorization p)
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)
      exact (pow_pos hp_pos _).ne'
  have hlog_inv : ∑ i : Fin m, Real.log (1 / Real.sin (θ i)) =
      -∑ i : Fin m, Real.log (Real.sin (θ i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [one_div, Real.log_inv]
  rw [hlog_inv, ← hlog_idx]
  linarith

/-- **Corollary 3B (Nonnegativity of the Adelic Jordan-Angle Excess).** -/
theorem adelic_jordan_excess_nonneg {m : ℕ} {idx : ℕ} {θ : Fin m → ℝ}
    (hsin_pos : ∀ i, 0 < Real.sin (θ i)) :
    0 ≤ (∑ p ∈ idx.primeFactors, (idx.factorization p : ℝ) * Real.log (p : ℝ)) +
      ∑ i : Fin m, Real.log (1 / Real.sin (θ i)) := by
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) ?_
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  · refine Finset.sum_nonneg fun i _ => Real.log_nonneg ?_
    exact (one_le_div (hsin_pos i)).mpr (Real.sin_le_one (θ i))

/-! ## Section 4: Prismatic `q`-Fermion Harmonicity vs. `q`-Boson `[p]_q`-Collision -/

/-- **Theorem 4A (Prismatic `q`-Fermion Zero-Collision Across Every Quotient Where `q` Is a Unit).**
Directly wraps `FermionCrossing.qFermionGram_isUnit_det`: in every commutative ring `R`
where `q` is invertible (in particular `ℤ[q] / ([p]_q)` since `q^p = 1` makes `q` a unit!),
the multi-particle free-fermion Gram determinant is a unit (zero `[p]_q`-collision). -/
theorem prismatic_fermion_unit_mod_qInt {R : Type*} [CommRing R] {q : R} (hq : IsUnit q)
    (k twoE : ℕ) :
    IsUnit (FermionCrossing.qFermionGram q k twoE).det :=
  FermionCrossing.qFermionGram_isUnit_det q hq k twoE

/-- **Theorem 4B (Prismatic `q`-Boson Atomic `[p]_q`-Collision for All `1 ≤ p ≤ n`).**
Directly wraps `FermionCrossing.qBosonPascal_dvd_qInt`: in every commutative ring `R`
and for every `1 ≤ p ≤ n`, `[p]_q` divides `det B_n(q)`, forcing an atomic collision on the
`[p]_q`-prism divisor of `D_Berk`. -/
theorem prismatic_boson_zero_mod_qInt {R : Type*} [CommRing R] (q : R)
    {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    FermionCrossing.qInt q p ∣
      (FermionCrossing.qBosonPascal q n).det :=
  FermionCrossing.qBosonPascal_dvd_qInt q hp1 hpn

/-! ## Section 5: CAT(0) Relative-Law Filtration Pairing Cauchy--Schwarz -/

/-- **Theorem 5 (Cauchy--Schwarz for the CAT(0) Relative-Law Filtration Pairing).** -/
theorem relLaw_cauchy_schwarz {r s : ℕ} (m : Fin r → Fin s → ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (wF : Fin r → ℝ) (wG : Fin s → ℝ) :
    (∑ i : Fin r, ∑ j : Fin s, m i j * wF i * wG j) ^ 2 ≤
    (∑ i : Fin r, ∑ j : Fin s, m i j * wF i ^ 2) *
    (∑ i : Fin r, ∑ j : Fin s, m i j * wG j ^ 2) := by
  set A := ∑ i : Fin r, ∑ j : Fin s, m i j * wF i ^ 2
  set B := ∑ i : Fin r, ∑ j : Fin s, m i j * wF i * wG j
  set C := ∑ i : Fin r, ∑ j : Fin s, m i j * wG j ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have heq : A * t ^ 2 + 2 * B * t + C =
        ∑ i : Fin r, ∑ j : Fin s, m i j * (t * wF i + wG j) ^ 2 := by
      simp only [A, B, C, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hm i j) (sq_nonneg _)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hm i j) (sq_nonneg _)
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [hA0] at hq
      have h2B : (2 : ℝ) * B ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp [h2B]; ring
      linarith
    simp [hA0, hB0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp] at hq
    have hnum : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp hq).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hApos))
    linarith

end BerkovichIntersection
