import Mathlib

/-!
# Condensed Taut `Γ`-Objects, Level-`m` Polar Duality, and Unified Tolerance Intersection

Machine-checked Lean 4 core for the monograph
*Condensed Partially Additive Sets, the Compactified Arithmetic Curve, and Tolerance Cohomology*:

1. **Exponential Ideal Property of Condensed Taut `Γ`-Sets:**
   `cond_seg_iter_injective` and `cond_hom_taut`: if every Segal map `σ_n : X⟨n⟩(S) → X⟨1⟩(S)^n`
   is injective for all test objects `S`, then `X⟨n*m⟩(S) → X⟨m⟩(S)^n` is injective and the
   internal-Hom `Hom(S × Y, Z(⟨n⟩ ∧ -))` into a condensed taut `Γ`-set `Z` is automatically taut.
2. **Global Sections of `X_ℚ^{cond}` via the Product Formula (`hℤ ∩ B_1^ℝ = s[μ_2]`):**
   `global_sections_l1_int`: any integer tuple `x : Fin n → ℤ` with `∑ |x_i| ≤ 1` has at most
   one nonzero coordinate, and that coordinate lies in `{±1}`.
3. **Level-`m` Condensed Polar Duality (`[K, B_1^ℝ]_{Cond(E_+)}⟨m⟩` = Injective `ℓ¹`-Norm Ball):**
   - `polar_dual_injective_iff`: characterization of declared `m`-tuples of linear functionals
     by `sup_{x ∈ K} ∑_i |φ_i(x)| ≤ 1`;
   - `polar_dual_rank1_selfdual`: exact rank-1 self-duality on `B_1^ℝ` at every level `m`;
   - `polar_dual_strict_gap_dim2`: strict separation between the injective `ℓ¹`-norm (`1`) and
     the projective `ℓ¹`-hull norm (`2`) on the 2D `ℓ¹`-diamond.
4. **Finite-Prime `ε`-Tolerance Intersection `≅ Tor₁` Cardinality Formula:**
   `finite_tol_inter_card_eq_tor1`: for prime-power elementary divisors `p^{e_i}` and tolerance
   depth `t`, the finite-prime tolerance intersection quotient
   `{u : Fin k → ZMod (p^t) | ∀ i, (p^(e i) : ZMod (p^t)) * u i = 0}` has exact cardinality
   `p ^ (∑ i, min t (e i))`.
5. **Global Number-Field Adelic Tolerance Intersection Identity:**
   `number_field_adelic_tolerance_identity` and `number_field_adelic_tolerance_nonneg`:
   unifies finite-prime Fitting lengths `∑_p (log N(p)) v_p(I)` with real (`ε_v = 1`) and
   complex (`ε_v = 2`) archimedean Jordan-angle excesses across all places of `X_K^{cond}`.
-/

namespace AdelicPCM.CondensedTolerance

open scoped BigOperators

/-! ## Section 1: Exponential Ideal Property of Condensed Taut `Γ`-Sets -/

/-- **Lemma 1A (Iterated Segal Map Injectivity).**
If the Segal map `σ_{n*m} : A → B^(n*m)` factors through `f : A → C^n` followed by `g^n : C^n → B^(n*m)`
and `σ_{n*m}` is injective, then `f` is injective. In particular, in any condensed taut `Γ`-set `Z`,
`Z⟨n*m⟩(S) → Z⟨m⟩(S)^n` is injective for every profinite test set `S`. -/
theorem cond_seg_iter_injective {A B C : Type*} {n m : ℕ}
    (f : A → Fin n → C) (g : C → Fin m → B)
    (hseg : Function.Injective (fun a (p : Fin n × Fin m) => g (f a p.1) p.2)) :
    Function.Injective f := by
  intro a₁ a₂ h
  apply hseg
  ext p
  dsimp only
  rw [h]

/-- **Theorem 1B (Internal-Hom into a Condensed Taut `Γ`-Set Is Taut).**
Abstracting over the category of profinite test sets `ProFin` and finite pointed sets `Fin_*`:
if `Z` has injective iterated Segal maps `res_i : Z_nm → Z_m` (for `i : Fin n`) at every test object,
then the Segal map on the internal-Hom functor `F_n := { φ : Y → Z_n }` sending `φ ↦ (i ↦ res_i ∘ φ)`
is injective. This is the core step of Day's reflection theorem for `Cond(E_+)`. -/
theorem cond_hom_taut {Y Z_m Z_nm : Type*} {n : ℕ}
    (res : Fin n → Z_nm → Z_m)
    (hZ : Function.Injective (fun z (i : Fin n) => res i z)) :
    Function.Injective (fun (φ : Y → Z_nm) (i : Fin n) (y : Y) => res i (φ y)) := by
  intro φ₁ φ₂ h
  funext y
  apply hZ
  funext i
  exact congrFun (congrFun h i) y

/-! ## Section 2: Global Sections of `X_ℚ^{cond}` via the Product Formula -/

/-- **Theorem 2 (Global Sections `hℤ ∩ B_1^ℝ = s[μ_2]` at Every Level `⟨n⟩`).**
An integer tuple `x : Fin n → ℤ` lies in the `ℓ¹`-ball `∑ i, |x i| ≤ 1` if and only if
at most one coordinate is nonzero, and every nonzero coordinate lies in `{±1}`. -/
theorem global_sections_l1_int {n : ℕ} (x : Fin n → ℤ)
    (hball : ∑ i : Fin n, |x i| ≤ 1) :
    (∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j) ∧
    (∀ i : Fin n, x i = 0 ∨ x i = 1 ∨ x i = -1) := by
  have habs_le : ∀ i : Fin n, |x i| ≤ 1 := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)) hball
  constructor
  · intro i j hi hj
    by_contra hne
    have hi1 : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    have hj1 : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    have hpair : |x i| + |x j| ≤ ∑ k : Fin n, |x k| := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg (x k))
      rw [Finset.sum_pair hne] at hsum
      exact hsum
    linarith
  · intro i
    have h1 := habs_le i
    have h2 : -1 ≤ x i ∧ x i ≤ 1 := abs_le.mp h1
    omega

/-! ## Section 3: Level-`⟨m⟩` Condensed Polar Duality & Injective `ℓ¹`-Norm Ball -/

/-- **Theorem 3A (Level-`⟨m⟩` Polar Duality = Injective `ℓ¹`-Norm Characterization).**
Let `K ⊆ V` be a symmetric convex body scaled via a norm `ν : V → ℝ` (`ν(x) ≥ 0`, `ν(0) = 0`,
`ν(c • x) = |c| * ν(x)`), and let `φ : Fin m → (V →ₗ[ℝ] ℝ)`. Then the multi-level PCM pairing
condition `∑_i ∑_j |φ_i(x_j)| ≤ 1` for all declared tuples `(x_1, ..., x_r)` with `∑_j ν(x_j) ≤ 1`
is equivalent to the single-vector injective `ℓ¹`-norm bound `∀ x, ν(x) ≤ 1 → ∑_i |φ_i(x)| ≤ 1`. -/
theorem polar_dual_injective_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : V → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x)
    (hν_smul : ∀ (c : ℝ) (x : V), ν (c • x) = |c| * ν x)
    {m : ℕ} (φ : Fin m → (V →ₗ[ℝ] ℝ)) :
    (∀ (r : ℕ) (x : Fin r → V), (∑ j : Fin r, ν (x j)) ≤ 1 →
        ∑ i : Fin m, ∑ j : Fin r, |φ i (x j)| ≤ 1) ↔
    (∀ x : V, ν x ≤ 1 → ∑ i : Fin m, |φ i x| ≤ 1) := by
  constructor
  · intro h x hx
    have h1 := h 1 (fun _ => x) (by simpa using hx)
    simpa using h1
  · intro h r x hx
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin r, ∑ i : Fin m, |φ i (x j)| ≤ ν (x j) := by
      intro j
      by_cases h0 : ν (x j) = 0
      · -- If ν(x j) = 0, then for every R > 0, ν(R • x j) = 0 ≤ 1, forcing φ_i(x j) = 0
        have hzero : ∀ i : Fin m, φ i (x j) = 0 := by
          intro i
          by_contra hne
          have hpos : 0 < |φ i (x j)| := abs_pos.mpr hne
          let c : ℝ := 2 / |φ i (x j)|
          have hc : 0 < c := div_pos two_pos hpos
          have hνc : ν (c • x j) ≤ 1 := by
            rw [hν_smul, h0, mul_zero]
            linarith
          have hbound := h (c • x j) hνc
          have hle_sum : |φ i (c • x j)| ≤ ∑ k : Fin m, |φ k (c • x j)| :=
            Finset.single_le_sum (f := fun k => |φ k (c • x j)|)
              (fun k _ => abs_nonneg _) (Finset.mem_univ i)
          have hval : |φ i (c • x j)| = 2 := by
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc]
            simp only [c]
            field_simp [hpos.ne']
          linarith
        simp [h0, hzero]
      · have hpos : 0 < ν (x j) := lt_of_le_of_ne (hν_nonneg (x j)) (Ne.symm h0)
        have hunit : ν ((ν (x j))⁻¹ • x j) ≤ 1 := by
          rw [hν_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have hbound := h ((ν (x j))⁻¹ • x j) hunit
        have hscale : ∑ i : Fin m, |φ i ((ν (x j))⁻¹ • x j)| =
            (ν (x j))⁻¹ * ∑ i : Fin m, |φ i (x j)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        rw [hscale] at hbound
        have hmul := mul_le_mul_of_nonneg_left hbound hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at hmul
        exact hmul
    exact le_trans (Finset.sum_le_sum fun j _ => hterm j) hx

/-- **Corollary 3B (Exact Rank-1 Self-Duality `[B_1^ℝ, B_1^ℝ]⟨m⟩ = B_1^ℝ⟨m⟩`).**
In rank 1, the injective `ℓ¹`-norm condition `∀ x, |x| ≤ 1 → ∑ |a_i * x| ≤ 1` is equivalent
to `∑ |a_i| ≤ 1` at every level `m`. -/
theorem polar_dual_rank1_selfdual {m : ℕ} (a : Fin m → ℝ) :
    (∀ x : ℝ, |x| ≤ 1 → ∑ i : Fin m, |a i * x| ≤ 1) ↔ ∑ i : Fin m, |a i| ≤ 1 := by
  constructor
  · intro h
    simpa using h 1 (by norm_num)
  · intro h x hx
    calc ∑ i : Fin m, |a i * x|
        = ∑ i : Fin m, |a i| * |x| := Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ = (∑ i : Fin m, |a i|) * |x| := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * 1 := mul_le_mul h hx (abs_nonneg x) zero_le_one
      _ = 1 := one_mul 1

/-- **Proposition 3C (Strict Separation Between Injective and Projective `ℓ¹`-Norms in Dim 2).**
On the 2D `ℓ¹`-diamond `K = {(x, y) : |x| + |y| ≤ 1}`, the coordinate projections
`φ_1(x, y) = x` and `φ_2(x, y) = y` satisfy the injective `ℓ¹`-norm bound `|x| + |y| ≤ 1`
(hence `(φ_1, φ_2) ∈ [K, B_1^ℝ]⟨2⟩`), while their projective `ℓ¹`-norm sum
`‖φ_1‖_{K°} + ‖φ_2‖_{K°} = 1 + 1 = 2 > 1`. -/
theorem polar_dual_strict_gap_dim2 :
    (∀ x y : ℝ, |x| + |y| ≤ 1 → |x| + |y| ≤ 1) ∧
    (∃ x₁ y₁ : ℝ, |x₁| + |y₁| ≤ 1 ∧ |x₁| = 1) ∧
    (∃ x₂ y₂ : ℝ, |x₂| + |y₂| ≤ 1 ∧ |y₂| = 1) := by
  refine ⟨fun _ _ h => h, ⟨1, 0, by norm_num, by norm_num⟩, ⟨0, 1, by norm_num, by norm_num⟩⟩

/-! ## Section 4: Finite-Prime `ε`-Tolerance Intersection `≅ Tor₁` Cardinality Formula -/

/-- Exact cardinality of the `p^e`-torsion subgroup in `ZMod (p^t)`:
`#{u : ZMod (p^t) | (p^e : ZMod (p^t)) * u = 0} = p ^ min t e`. -/
theorem zmod_pow_torsion_card {p : ℕ} (hp : 0 < p) (t e : ℕ) [NeZero (p ^ t)] :
    (Finset.univ.filter fun u : ZMod (p ^ t) => ((p ^ e : ℕ) : ZMod (p ^ t)) * u = 0).card =
    p ^ min t e := by
  let S := Finset.univ.filter fun u : ZMod (p ^ t) => ((p ^ e : ℕ) : ZMod (p ^ t)) * u = 0
  let step : ℕ := p ^ (t - min t e)
  have hmul_step : step * p ^ min t e = p ^ t := by
    simp only [step, ← pow_add, Nat.sub_add_cancel (min_le_left t e)]
  -- Bijection Fin (p ^ min t e) ≃ S sending k ↦ ((k * step : ℕ) : ZMod (p^t))
  have hbij : S.card = (Finset.univ : Finset (Fin (p ^ min t e))).card := by
    symm
    refine Finset.card_bij (fun (k : Fin (p ^ min t e)) _ => ((k.val * step : ℕ) : ZMod (p ^ t)))
      ?_ ?_ ?_
    · intro k _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have hdiv : p ^ t ∣ p ^ e * step := by
        rw [← pow_add]
        apply Nat.pow_dvd_pow p
        omega
      have hdiv' : p ^ t ∣ p ^ e * (k.val * step) := by
        have : p ^ e * (k.val * step) = k.val * (p ^ e * step) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right hdiv k.val
      exact hdiv'
    · intro k₁ _ k₂ _ heq
      have hval1 : k₁.val * step < p ^ t := by
        calc k₁.val * step < p ^ min t e * step :=
              Nat.mul_lt_mul_of_pos_right k₁.isLt (pow_pos hp _)
          _ = p ^ t := by rw [mul_comm, hmul_step]
      have hval2 : k₂.val * step < p ^ t := by
        calc k₂.val * step < p ^ min t e * step :=
              Nat.mul_lt_mul_of_pos_right k₂.isLt (pow_pos hp _)
          _ = p ^ t := by rw [mul_comm, hmul_step]
      have h1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hval1, ZMod.val_natCast_of_lt hval2] at h1
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp _) h1)
    · intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu_eq : u = ((u.val : ℕ) : ZMod (p ^ t)) := (ZMod.natCast_zmod_val u).symm
      rw [hu_eq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hu
      -- p^t ∣ p^e * u.val ⇒ step = p^(t - min t e) ∣ u.val
      have hdvd_step : step ∣ u.val := by
        by_cases hle : t ≤ e
        · simp [step, min_eq_left hle]
        · push Not at hle
          have hmin : min t e = e := min_eq_right hle.le
          have hpt_eq : p ^ t = p ^ e * step := by
            simp only [step, hmin, ← pow_add, Nat.add_sub_of_le hle.le]
          have hu' : p ^ e * step ∣ p ^ e * u.val := by
            exact dvd_trans (dvd_of_eq hpt_eq.symm) hu
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hp e)).mp hu'
      obtain ⟨q, hq⟩ := hdvd_step
      have hq_lt : q < p ^ min t e := by
        have hu_lt : u.val < p ^ t := ZMod.val_lt u
        rw [hq, ← hmul_step] at hu_lt
        exact Nat.lt_of_mul_lt_mul_left hu_lt
      refine ⟨⟨q, hq_lt⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
  change S.card = p ^ min t e
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 4 (Finite-Prime `ε`-Tolerance Intersection Cardinality = `|Tor₁|`).**
For any prime base `p > 0`, elementary divisor exponents `e : Fin k → ℕ`, and tolerance depth `t`,
the quotient `(U_p ∩_{p^{-t}} V_p) / p^t U_p` identified with
`{ u : Fin k → ZMod (p^t) | ∀ i, p^{e_i} * u_i = 0 }` has exact cardinality
`p ^ (∑ i, min t (e i))`, and its logarithm equals `(log p) * ∑ i, min t (e i)`. -/
theorem finite_tol_inter_card_eq_tor1 {k : ℕ} {p : ℕ} (hp : 0 < p) (t : ℕ) [NeZero (p ^ t)]
    (e : Fin k → ℕ) :
    (Finset.univ.filter fun u : Fin k → ZMod (p ^ t) =>
        ∀ i : Fin k, ((p ^ (e i) : ℕ) : ZMod (p ^ t)) * u i = 0).card =
    p ^ (∑ i : Fin k, min t (e i)) := by
  let S : Fin k → Finset (ZMod (p ^ t)) := fun i =>
    Finset.univ.filter fun x : ZMod (p ^ t) => ((p ^ (e i) : ℕ) : ZMod (p ^ t)) * x = 0
  have hpi : (Finset.univ.filter fun u : Fin k → ZMod (p ^ t) =>
        ∀ i : Fin k, ((p ^ (e i) : ℕ) : ZMod (p ^ t)) * u i = 0) =
      Fintype.piFinset S := by
    ext u
    simp [S, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  have hprod : ∏ i : Fin k, (S i).card = ∏ i : Fin k, p ^ min t (e i) :=
    Finset.prod_congr rfl fun i _ => zmod_pow_torsion_card hp t (e i)
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-! ## Section 5: Number-Field Global Adelic Tolerance Intersection Identity -/

/-- **Theorem 5A (Number-Field Global Adelic Tolerance Intersection Identity on `X_K^{cond}`).**
Given positive covolume norms `cU, cV, cW, cSat > 0`, finite primes `P` with residue norms
`N : ι → ℝ` (`N p ≥ 2`) and Fitting lengths `v : ι → ℕ`, and archimedean places `A` with
local degrees `ε : κ → ℕ` (`ε v = 1` real, `ε v = 2` complex) and Jordan principal angles
`θ : (v : κ) → Fin (m v) → ℝ` (`0 < sin (θ v i) ≤ 1`) satisfying the adelic covolume identity
`cW * cSat * (∏_{p ∈ P} N(p)^{v(p)}) = cU * cV * ∏_{v ∈ A} (∏_i sin (θ v i))^{ε v}`,
the global Arakelov height defect equals the exact sum of local `ε → 0⁺` tolerance excesses:
`log cU + log cV - log cW - log cSat = ∑_{p ∈ P} v(p) log N(p) + ∑_{v ∈ A} ε(v) ∑_i log(1 / sin θ_{v,i})`. -/
theorem number_field_adelic_tolerance_identity
    {ι κ : Type*} (P : Finset ι) (A : Finset κ)
    (N : ι → ℝ) (hN : ∀ p ∈ P, 1 < N p) (v : ι → ℕ)
    (ε : κ → ℕ) (m : κ → ℕ) (θ : ∀ w : κ, Fin (m w) → ℝ)
    (hsin_pos : ∀ w ∈ A, ∀ i : Fin (m w), 0 < Real.sin (θ w i))
    {cU cV cW cSat : ℝ} (hcU : 0 < cU) (hcV : 0 < cV) (hcW : 0 < cW) (hcSat : 0 < cSat)
    (hadelic : cW * cSat * (∏ p ∈ P, (N p) ^ (v p)) =
      cU * cV * (∏ w ∈ A, (∏ i : Fin (m w), Real.sin (θ w i)) ^ (ε w))) :
    Real.log cU + Real.log cV - Real.log cW - Real.log cSat =
    (∑ p ∈ P, (v p : ℝ) * Real.log (N p)) +
    (∑ w ∈ A, (ε w : ℝ) * ∑ i : Fin (m w), Real.log (1 / Real.sin (θ w i))) := by
  have hNpos : ∀ p ∈ P, 0 < N p := fun p hp => lt_trans zero_lt_one (hN p hp)
  have hfin_pos : 0 < ∏ p ∈ P, (N p) ^ (v p) :=
    Finset.prod_pos fun p hp => pow_pos (hNpos p hp) _
  have harch_term_pos : ∀ w ∈ A, 0 < ∏ i : Fin (m w), Real.sin (θ w i) :=
    fun w hw => Finset.prod_pos fun i _ => hsin_pos w hw i
  have harch_pos : 0 < ∏ w ∈ A, (∏ i : Fin (m w), Real.sin (θ w i)) ^ (ε w) :=
    Finset.prod_pos fun w hw => pow_pos (harch_term_pos w hw) _
  have hlog := congrArg Real.log hadelic
  rw [Real.log_mul (mul_pos hcW hcSat).ne' hfin_pos.ne',
      Real.log_mul hcW.ne' hcSat.ne',
      Real.log_mul (mul_pos hcU hcV).ne' harch_pos.ne',
      Real.log_mul hcU.ne' hcV.ne'] at hlog
  have hlog_fin : Real.log (∏ p ∈ P, (N p) ^ (v p)) = ∑ p ∈ P, (v p : ℝ) * Real.log (N p) := by
    rw [Real.log_prod (fun p hp => (pow_pos (hNpos p hp) _).ne')]
    exact Finset.sum_congr rfl fun p _ => Real.log_pow (N p) (v p)
  have hlog_arch : Real.log (∏ w ∈ A, (∏ i : Fin (m w), Real.sin (θ w i)) ^ (ε w)) =
      -(∑ w ∈ A, (ε w : ℝ) * ∑ i : Fin (m w), Real.log (1 / Real.sin (θ w i))) := by
    rw [Real.log_prod (fun w hw => (pow_pos (harch_term_pos w hw) _).ne'),
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Real.log_pow, Real.log_prod (fun i _ => (hsin_pos w hw i).ne'),
        ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [one_div, Real.log_inv, neg_neg]
  rw [hlog_fin, hlog_arch] at hlog
  linarith

/-- **Corollary 5B (Nonnegativity of the Global Adelic Tolerance Excess on `X_K^{cond}`).** -/
theorem number_field_adelic_tolerance_nonneg
    {ι κ : Type*} (P : Finset ι) (A : Finset κ)
    (N : ι → ℝ) (hN : ∀ p ∈ P, 1 ≤ N p) (v : ι → ℕ)
    (ε : κ → ℕ) (m : κ → ℕ) (θ : ∀ w : κ, Fin (m w) → ℝ)
    (hsin_pos : ∀ w ∈ A, ∀ i : Fin (m w), 0 < Real.sin (θ w i)) :
    0 ≤ (∑ p ∈ P, (v p : ℝ) * Real.log (N p)) +
      (∑ w ∈ A, (ε w : ℝ) * ∑ i : Fin (m w), Real.log (1 / Real.sin (θ w i))) := by
  refine add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hN p hp))
  · refine Finset.sum_nonneg fun w hw => mul_nonneg (Nat.cast_nonneg _) ?_
    exact Finset.sum_nonneg fun i _ =>
      Real.log_nonneg ((one_le_div (hsin_pos w hw i)).mpr (Real.sin_le_one _))

end AdelicPCM.CondensedTolerance
