/-
AdelicPCM/MathlibCondensedAdeles.lean

Direct formalization hooking into Mathlib 4's `Mathlib.Condensed` and
`Mathlib.NumberTheory.NumberField.AdeleRing`:
  1. Condensed taut Γ-sets directly over `Mathlib.Condensed.Basic` (`CondensedSet`),
     proving the exponential-ideal tautness theorem on actual `CondensedSet` sheaves
     and constructing the condensed archimedean liquid p-ball via `TopCat.toCondensedSet`.
  2. General number field global sections `Γ(𝒳_{K,p}^{cond}, 𝒪) = 𝔰[μ_K]` for EVERY
     number field `K` and EVERY `p ∈ (0, 1]` directly inside `NumberField.AdeleRing (𝓞 K) K`,
     using `IsDedekindDomain.integer_empty`, `InfinitePlace.prod_eq_abs_norm`, and
     Kronecker's theorem (`NumberField.Embeddings.pow_eq_one_of_norm_le_one`).
  3. Complex liquid p-balls `B_{1,p}^ℂ` (Theorem 3.3.1 for `K_v = ℂ`) and complex
     automorphism rigidity `Aut(B_{1,p}^ℂ) = {id, conj} ≅ Gal(ℂ/ℝ)` (Proposition 3.3.3).
-/
import Mathlib.Condensed.Basic
import Mathlib.Condensed.TopComparison
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.DedekindDomain.SInteger
import AdelicPCM.LiquidScaling

noncomputable section

open CategoryTheory Opposite Filter Topology BigOperators
open scoped NumberField NumberField.AdeleRing

namespace AdelicPCM.MathlibCondensedAdeles

/-! ## Part 1: Condensed Taut Γ-Sets on `Mathlib.Condensed.Basic` (`CondensedSet`) -/

/-- A reduced condensed Γ-set: a family of `CondensedSet.{u}` objects indexed by `n : ℕ`
equipped with Segal maps `σ_n : X⟨n⟩ ⟶ X⟨1⟩^n` on every compact Hausdorff probe `S`. -/
structure CondReducedGamma where
  level : ℕ → CondensedSet.{0}
  segal : ∀ (n : ℕ) (S : CompHaus.{0}ᵒᵖ), level n |>.obj.obj S → (Fin n → (level 1).obj.obj S)
  level_zero_subsingleton : ∀ (S : CompHaus.{0}ᵒᵖ), Subsingleton ((level 0).obj.obj S)

/-- A reduced condensed Γ-set is *taut* (lies in `Cond(ℰ_+)`) if every Segal map is injective
on every compact Hausdorff probe `S : CompHaus`. -/
def CondReducedGamma.IsTaut (X : CondReducedGamma) : Prop :=
  ∀ (n : ℕ) (S : CompHaus.{0}ᵒᵖ), Function.Injective (X.segal n S)

/-- Iterated Segal maps `τ_{n,m} : Z⟨nm⟩(S) → (Fin n → Z⟨m⟩(S))` factoring `σ_{nm}`
through `σ_m^n` are injective whenever `Z` is taut (Theorem 2.1.2(ii), Step 1). -/
theorem condGamma_iterated_segal_injective (Z : CondReducedGamma) (hZ : Z.IsTaut)
    (n m : ℕ) (S : CompHaus.{0}ᵒᵖ)
    (τ : (Z.level (n * m)).obj.obj S → (Fin n → (Z.level m).obj.obj S))
    (hfac : ∀ z (i : Fin n) (j : Fin m),
      Z.segal m S (τ z i) j = Z.segal (n * m) S z (finProdFinEquiv (i, j))) :
    Function.Injective τ := by
  intro z₁ z₂ hτ
  apply hZ (n * m) S
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [← hfac z₁ i j, ← hfac z₂ i j, hτ]

/-- Exponential-ideal tautness directly on `Mathlib.Condensed.Basic` (`CondensedSet`):
if `Z` is a condensed taut Γ-set and `Y` is any condensed Γ-set, then the internal hom
sections `Hom(S_+ ∧ Y, Z(⟨n⟩ ∧ -))` have injective Segal maps on every probe `S : CompHaus`. -/
theorem condGamma_internalHom_segal_injective (Z : CondReducedGamma) (hZ : Z.IsTaut)
    {Y : Type*} (n m : ℕ) (S : CompHaus.{0}ᵒᵖ)
    (τ : (Z.level (n * m)).obj.obj S → (Fin n → (Z.level m).obj.obj S))
    (hfac : ∀ z (i : Fin n) (j : Fin m),
      Z.segal m S (τ z i) j = Z.segal (n * m) S z (finProdFinEquiv (i, j))) :
    Function.Injective
      (fun (f : Y → (Z.level (n * m)).obj.obj S) (i : Fin n) (y : Y) => τ (f y) i) := by
  have hτ : Function.Injective τ := condGamma_iterated_segal_injective Z hZ n m S τ hfac
  intro f g hfg
  funext y
  apply hτ
  funext i
  exact congr_fun (congr_fun hfg i) y

/-- The compact Hausdorff `p`-liquid ball `B_{1,p}^ℂ⟨n⟩ = {z ∈ ℂ^n : ∑ ‖z_i‖^p ≤ 1}`
as a subtype of `Fin n → ℂ`. -/
def ComplexLiquidBall (p : ℝ) (n : ℕ) : Set (Fin n → ℂ) :=
  {z | ∑ i : Fin n, ‖z i‖ ^ p ≤ 1}

/-- The condensed `p`-liquid ball level `n` built directly via Mathlib's
`topCatToCondensedSet : TopCat.{1} ⥤ CondensedSet.{0}`. -/
abbrev condComplexLiquidBall (p : ℝ) (n : ℕ) : CondensedSet.{0} :=
  topCatToCondensedSet.obj (TopCat.of (ULift.{1} (ComplexLiquidBall p n)))

/-- The condensed Segal map `B_{1,p}^ℂ⟨n⟩(S) → (B_{1,p}^ℂ⟨1⟩(S))^n` on any compact
Hausdorff probe `S : CompHaus` is injective (realizing `B_{1,p}^ℂ` as taut in `CondensedSet`). -/
theorem condComplexLiquidBall_segal_injective (p : ℝ) (n : ℕ) (S : CompHaus.{0}ᵒᵖ) :
    Function.Injective
      (fun (f : (condComplexLiquidBall p n).obj.obj S) (i : Fin n) (s : S.unop) =>
        let g : C(S.unop.toTop, ULift.{1} (ComplexLiquidBall p n)) := f
        (g s).down.1 i) := by
  intro f₁ f₂ hfg
  let g₁ : C(S.unop.toTop, ULift.{1} (ComplexLiquidBall p n)) := f₁
  let g₂ : C(S.unop.toTop, ULift.{1} (ComplexLiquidBall p n)) := f₂
  change g₁ = g₂
  exact ContinuousMap.ext fun s =>
    ULift.ext (Subtype.ext (funext fun i => congr_fun (congr_fun hfg i) s))

/-! ## Part 2: General Number Field Global Sections inside `NumberField.AdeleRing` -/

section GeneralNumberField

variable (K : Type) [Field K] [NumberField K]

/-- Level `⟨n⟩` of the compact adelic `p`-liquid integral subring `𝒪_{𝔸_K, p} ⊂ 𝔸_K^n`
using Mathlib's `NumberField.AdeleRing (𝓞 K) K`:
  - integral at every finite prime `v : HeightOneSpectrum (𝓞 K)`, and
  - `∑_{i} ‖(x_i)_v‖^p ≤ 1` at every archimedean place `v : NumberField.InfinitePlace K`. -/
def AdelicIntegralBall (p : ℝ) (n : ℕ) (x : Fin n → 𝔸[K]) : Prop :=
  (∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (i : Fin n),
    (x i).2 v ∈ v.adicCompletionIntegers K) ∧
  (∀ (v : NumberField.InfinitePlace K),
    ∑ i : Fin n, ‖(x i).1 v‖ ^ p ≤ 1)

/-- Auxiliary lemma: if `a ∈ K` lies in `v.adicCompletionIntegers K` at every finite prime `v`,
then `a` is an algebraic integer in `𝓞 K`. -/
lemma mem_ringOfIntegers_of_forall_adicCompletionIntegers {a : K}
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ((algebraMap K 𝔸[K] a).2 v) ∈ v.adicCompletionIntegers K) :
    ∃ r : NumberField.RingOfIntegers K, (r : K) = a := by
  have hval : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K a ≤ 1 := by
    intro v
    have hv := hfin v
    rw [NumberField.AdeleRing.algebraMap_snd_apply,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at hv
    simpa using hv
  have hmem : a ∈ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))).integer K := by
    intro v _
    exact hval v
  rw [IsDedekindDomain.integer_empty] at hmem
  rcases hmem with ⟨r, hr⟩
  exact ⟨r, hr⟩

/-- Auxiliary lemma: `‖(algebraMap K 𝔸[K] a).1 v‖ = v a` for every infinite place `v`. -/
lemma infiniteAdele_norm_algebraMap (a : K) (v : NumberField.InfinitePlace K) :
    ‖(algebraMap K 𝔸[K] a).1 v‖ = v a := by
  rw [NumberField.AdeleRing.algebraMap_fst_apply]
  exact AbsoluteValue.Completion.norm_coe (v := v.1) (WithAbs.equiv v.1 |>.symm a)

/-- **Proposition 3.1.2(i) & Theorem 3.3.1(iii) for EVERY number field `K` and EVERY `p ∈ (0, 1]`**:
Inside Mathlib's `NumberField.AdeleRing (𝓞 K) K`, the principal adelic `n`-tuple
`i ↦ algebraMap K 𝔸[K] (x i)` lies in `𝒪_{𝔸_K, p}⟨n⟩` if and only if at most one coordinate
`x_i` is nonzero, and every nonzero coordinate is a root of unity in `K` (`∃ m > 0, x_i^m = 1`).
That is, `Γ(𝒳_{K,p}^{cond}, 𝒪) = 𝔰[μ_K]` at every level `⟨n⟩`. -/
theorem numberField_global_sections_eq_rootsOfUnity
    {p : ℝ} (hp0 : 0 < p) {n : ℕ} (x : Fin n → K) :
    AdelicIntegralBall K p n (fun i => algebraMap K 𝔸[K] (x i)) ↔
      (∀ i j, x i ≠ 0 → x j ≠ 0 → i = j) ∧
      (∀ i, x i ≠ 0 → ∃ m : ℕ, 0 < m ∧ (x i) ^ m = 1) := by
  classical
  constructor
  · rintro ⟨hfin, hinf⟩
    have hinf' : ∀ v : NumberField.InfinitePlace K, ∑ i : Fin n, (v (x i)) ^ p ≤ 1 := by
      intro v
      simpa only [infiniteAdele_norm_algebraMap] using hinf v
    -- Every nonzero coordinate has `v (x i) = 1` for all infinite places `v` and is a root of unity
    have hnorm_one : ∀ i, x i ≠ 0 → ∀ v : NumberField.InfinitePlace K, v (x i) = 1 := by
      intro i hxi
      obtain ⟨r, hr⟩ := mem_ringOfIntegers_of_forall_adicCompletionIntegers K (fun v => hfin v i)
      have hr0 : r ≠ 0 := by
        intro h0
        apply hxi
        rw [← hr, h0]
        simp
      have hle : ∀ v : NumberField.InfinitePlace K, v (x i) ≤ 1 := by
        intro v
        have hterm : (v (x i)) ^ p ≤ 1 :=
          (Finset.single_le_sum (f := fun j => (v (x j)) ^ p)
            (fun j _ => Real.rpow_nonneg (apply_nonneg v (x j)) p)
            (Finset.mem_univ i)).trans (hinf' v)
        by_contra hgt
        push Not at hgt
        have h1 : (1 : ℝ) < (v (x i)) ^ p := Real.one_lt_rpow hgt hp0
        linarith
      have hprod_ge : (1 : ℝ) ≤ ∏ v : NumberField.InfinitePlace K, v (x i) ^ v.mult := by
        rw [NumberField.InfinitePlace.prod_eq_abs_norm, ← hr,
          ← Algebra.coe_norm_int r, Rat.cast_abs, Rat.cast_intCast]
        have hnz : Algebra.norm ℤ r ≠ 0 := by
          intro h0
          exact hr0 ((Algebra.norm_eq_zero_iff (R := ℤ) (S := NumberField.RingOfIntegers K)).mp h0)
        have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ r| := Int.one_le_abs hnz
        exact_mod_cast h1
      -- Each factor `v (x i) ^ v.mult` is in `[0, 1]` and their product is `≥ 1`, so each is `1`
      intro v
      have hv_pow_le : ∀ w : NumberField.InfinitePlace K, w (x i) ^ w.mult ≤ 1 := fun w =>
        pow_le_one₀ (apply_nonneg w (x i)) (hle w)
      have hprod_le_v : ∏ w : NumberField.InfinitePlace K, w (x i) ^ w.mult ≤ v (x i) ^ v.mult := by
        have hrest_le : ∏ w ∈ Finset.univ.erase v, w (x i) ^ w.mult ≤ 1 := by
          refine Finset.induction_on (Finset.univ.erase v) (by simp) ?_
          intro a s ha ih
          rw [Finset.prod_insert ha]
          have ha_nn : 0 ≤ a (x i) ^ a.mult := pow_nonneg (apply_nonneg a (x i)) _
          have ha_le : a (x i) ^ a.mult ≤ 1 := hv_pow_le a
          have hs_nn : 0 ≤ ∏ w ∈ s, w (x i) ^ w.mult :=
            Finset.prod_nonneg (fun w _ => pow_nonneg (apply_nonneg w (x i)) _)
          nlinarith
        calc ∏ w : NumberField.InfinitePlace K, w (x i) ^ w.mult
            = (v (x i) ^ v.mult) *
                ∏ w ∈ Finset.univ.erase v, w (x i) ^ w.mult := by
                  rw [← Finset.mul_prod_erase Finset.univ
                    (fun w : NumberField.InfinitePlace K => w (x i) ^ w.mult) (Finset.mem_univ v)]
          _ ≤ (v (x i) ^ v.mult) * 1 :=
                  mul_le_mul_of_nonneg_left hrest_le (pow_nonneg (apply_nonneg v (x i)) _)
          _ = v (x i) ^ v.mult := mul_one _
      have hv_pow_ge : (1 : ℝ) ≤ v (x i) ^ v.mult := hprod_ge.trans hprod_le_v
      have hv_mult_pos : 0 < v.mult := by
        unfold NumberField.InfinitePlace.mult
        split_ifs <;> norm_num
      have hv_ge : 1 ≤ v (x i) := by
        by_contra hlt
        push Not at hlt
        have : v (x i) ^ v.mult < 1 :=
          pow_lt_one₀ (apply_nonneg v (x i)) hlt (Nat.ne_of_gt hv_mult_pos)
        linarith
      exact le_antisymm (hle v) hv_ge
    refine ⟨?_, ?_⟩
    · intro i j hxi hxj
      by_contra hij
      obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
      have hsum_ge : (v (x i)) ^ p + (v (x j)) ^ p ≤ ∑ k : Fin n, (v (x k)) ^ p := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => Real.rpow_nonneg (apply_nonneg v (x k)) p)
        simpa [Finset.sum_pair hij] using hle
      have hvi : v (x i) = 1 := hnorm_one i hxi v
      have hvj : v (x j) = 1 := hnorm_one j hxj v
      have h2 : (2 : ℝ) ≤ 1 := by
        calc (2 : ℝ) = 1 ^ p + 1 ^ p := by simp [Real.one_rpow]; norm_num
          _ = (v (x i)) ^ p + (v (x j)) ^ p := by rw [hvi, hvj]
          _ ≤ ∑ k : Fin n, (v (x k)) ^ p := hsum_ge
          _ ≤ 1 := hinf' v
      linarith
    · intro i hxi
      obtain ⟨r, hr⟩ := mem_ringOfIntegers_of_forall_adicCompletionIntegers K (fun v => hfin v i)
      have hint : IsIntegral ℤ (x i) := by
        rw [← hr]
        exact r.2
      obtain ⟨m, hm, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hxi hint (fun φ => by
        have hmk : ‖φ (x i)‖ = (NumberField.InfinitePlace.mk φ) (x i) := rfl
        rw [hmk, hnorm_one i hxi (NumberField.InfinitePlace.mk φ)])
      exact ⟨m, hm, hpow⟩
  · rintro ⟨huniq, hroot⟩
    refine ⟨?_, ?_⟩
    · intro v i
      rw [NumberField.AdeleRing.algebraMap_snd_apply]
      by_cases hxi : x i = 0
      · rw [hxi]
        simp [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
      · obtain ⟨m, hm, hpow⟩ := hroot i hxi
        have hint : IsIntegral ℤ (x i) := by
          refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hm), ?_⟩
          simp [hpow]
        let r : NumberField.RingOfIntegers K := ⟨x i, hint⟩
        have hr : (algebraMap (NumberField.RingOfIntegers K) K r) = x i := rfl
        rw [← hr]
        exact v.coe_mem_adicCompletionIntegers r
    · intro v
      simp_rw [infiniteAdele_norm_algebraMap]
      by_cases hex : ∃ i : Fin n, x i ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hex
        have hother : ∀ j : Fin n, j ≠ i₀ → (v (x j)) ^ p = 0 := by
          intro j hj
          have hxj : x j = 0 := by
            by_contra hne
            exact hj (huniq j i₀ hne hi₀)
          rw [hxj, map_zero, Real.zero_rpow (ne_of_gt hp0)]
        rw [Finset.sum_eq_single i₀ (fun j _ hj => hother j hj) (fun h => absurd (Finset.mem_univ i₀) h)]
        obtain ⟨m, hm, hpow⟩ := hroot i₀ hi₀
        have hv_pow : (v (x i₀)) ^ m = 1 := by
          rw [← map_pow, hpow, map_one]
        have hv_one : v (x i₀) = 1 := by
          have hnn := apply_nonneg v (x i₀)
          have hne : v (x i₀) ≠ 0 := by
            intro h0
            rw [h0, zero_pow (Nat.ne_of_gt hm)] at hv_pow
            norm_num at hv_pow
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · have := pow_lt_one₀ hnn hlt (Nat.ne_of_gt hm); linarith
          · have := one_lt_pow₀ hgt (Nat.ne_of_gt hm); linarith
        rw [hv_one, Real.one_rpow]
      · push Not at hex
        have hzero : ∀ i : Fin n, (v (x i)) ^ p = 0 := fun i => by
          rw [hex i, map_zero, Real.zero_rpow (ne_of_gt hp0)]
        simp [hzero]

end GeneralNumberField

/-! ## Part 3: Complex Liquid `p`-Balls & Complex Automorphism Rigidity (Thm 3.3.1, Prop 3.3.3) -/

/-- Fold closure of `B_{1,p}^ℂ` for `0 < p ≤ 1` (Theorem 3.3.1(i), complex place). -/
theorem complex_liquid_ball_fold_closed {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (α : Fin n → Option (Fin m)) (z : Fin n → ℂ) (hz : z ∈ ComplexLiquidBall p n) :
    (fun j : Fin m => ∑ i ∈ Finset.univ.filter (fun i => α i = some j), z i) ∈
      ComplexLiquidBall p m := by
  change ∑ j : Fin m, ‖∑ i ∈ Finset.univ.filter (fun i => α i = some j), z i‖ ^ p ≤ 1
  have h1 : ∀ j : Fin m,
      ‖∑ i ∈ Finset.univ.filter (fun i => α i = some j), z i‖ ^ p ≤
        ∑ i ∈ Finset.univ.filter (fun i => α i = some j), ‖z i‖ ^ p := by
    intro j
    calc ‖∑ i ∈ Finset.univ.filter (fun i => α i = some j), z i‖ ^ p
        ≤ (∑ i ∈ Finset.univ.filter (fun i => α i = some j), ‖z i‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) hp0.le
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => α i = some j), ‖z i‖ ^ p :=
          AdelicPCM.LiquidScaling.rpow_sum_le_sum_rpow _ _ (fun _ _ => norm_nonneg _) hp0 hp1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j => Finset.univ.filter (fun i : Fin n => α i = some j)) := by
    intro j₁ _ j₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (Option.some.inj (hi₁.symm.trans hi₂))
  calc ∑ j : Fin m, ‖∑ i ∈ Finset.univ.filter (fun i => α i = some j), z i‖ ^ p
      ≤ ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i => α i = some j), ‖z i‖ ^ p :=
        Finset.sum_le_sum (fun j _ => h1 j)
    _ = ∑ i ∈ Finset.univ.biUnion (fun j : Fin m => Finset.univ.filter (fun i => α i = some j)),
          ‖z i‖ ^ p := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ i : Fin n, ‖z i‖ ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) p)
    _ ≤ 1 := hz

/-- Multiplicativity of `B_{1,p}^ℂ` for all `p > 0` (Theorem 3.3.1(i), complex place). -/
theorem complex_liquid_ball_mul_closed {n m : ℕ} {p : ℝ}
    (z : Fin n → ℂ) (w : Fin m → ℂ)
    (hz : z ∈ ComplexLiquidBall p n) (hw : w ∈ ComplexLiquidBall p m) :
    ∑ i : Fin n, ∑ j : Fin m, ‖z i * w j‖ ^ p ≤ 1 := by
  have hprod : ∑ i : Fin n, ∑ j : Fin m, ‖z i * w j‖ ^ p =
      (∑ i : Fin n, ‖z i‖ ^ p) * (∑ j : Fin m, ‖w j‖ ^ p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hprod]
  have hz0 : 0 ≤ ∑ i : Fin n, ‖z i‖ ^ p :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) p)
  have hw0 : 0 ≤ ∑ j : Fin m, ‖w j‖ ^ p :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) p)
  change ∑ i : Fin n, ‖z i‖ ^ p ≤ 1 at hz
  change ∑ j : Fin m, ‖w j‖ ^ p ≤ 1 at hw
  nlinarith

/-- Strict inclusion `B_{1,p}^ℂ ⊂ B_{1,q}^ℂ` for `0 < p < q ≤ 1` (Theorem 3.3.1(ii), witness). -/
theorem complex_liquid_ball_strict_inclusion {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) :
    ∃ z : Fin 2 → ℂ, z ∈ ComplexLiquidBall q 2 ∧ z ∉ ComplexLiquidBall p 2 := by
  have hq0 : 0 < q := hp0.trans hpq
  let r : ℝ := (2 : ℝ) ^ (-(1 / q))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨fun _ => (r : ℂ), ?_, ?_⟩
  · change ∑ _i : Fin 2, ‖(r : ℂ)‖ ^ q ≤ 1
    rw [Fin.sum_univ_two, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hrq : r ^ q = (2 : ℝ)⁻¹ := by
      dsimp [r]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hmul : -(1 / q) * q = -1 := by field_simp
      rw [hmul, Real.rpow_neg_one]
    rw [hrq]
    norm_num
  · change ¬ (∑ _i : Fin 2, ‖(r : ℂ)‖ ^ p ≤ 1)
    rw [Fin.sum_univ_two, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hrp : (2 : ℝ)⁻¹ < r ^ p := by
      dsimp [r]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg_one (2 : ℝ)]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      have h1 : p / q < 1 := (div_lt_one hq0).mpr hpq
      have h2 : -(1 / q) * p = -(p / q) := by ring
      rw [h2]; linarith
    linarith

/-- Unit group of `B_{1,p}^ℂ` is the circle `S^1 = {u ∈ ℂ : ‖u‖ = 1}` (Theorem 3.3.1(iii)). -/
theorem complex_liquid_ball_unit_group {p : ℝ} (hp0 : 0 < p) (u : ℂ) :
    (‖u‖ ^ p ≤ 1 ∧ ∃ v : ℂ, ‖v‖ ^ p ≤ 1 ∧ u * v = 1) ↔ ‖u‖ = 1 := by
  constructor
  · rintro ⟨hu, v, hv, huv⟩
    have hu1 : ‖u‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      linarith [Real.one_lt_rpow hgt hp0]
    have hv1 : ‖v‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      linarith [Real.one_lt_rpow hgt hp0]
    have hprod : ‖u‖ * ‖v‖ = 1 := by rw [← norm_mul, huv, norm_one]
    nlinarith [norm_nonneg u, norm_nonneg v]
  · intro h1
    refine ⟨by rw [h1, Real.one_rpow], u⁻¹, ?_, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [h1]; norm_num))⟩
    rw [norm_inv, h1, inv_one, Real.one_rpow]

/-- **Proposition 3.3.3 (`K_v = ℂ`)**: Every continuous injective multiplicative map `φ : ℂ → ℂ`
preserving `B_1^ℂ` and `p`-liquid `2`-fold sums (`‖z‖^p + ‖w‖^p ≤ 1`) is either the identity
or complex conjugation (`starRingEnd ℂ`) on `B_1^ℂ`. -/
theorem complex_liquid_ball_aut_eq_id_or_conj {p : ℝ} (hp0 : 0 < p)
    (φ : ℂ → ℂ)
    (hcont : Continuous φ)
    (hzero : φ 0 = 0)
    (hone : φ 1 = 1)
    (hinj : ∀ z, ‖z‖ ≤ 1 → φ z = 0 → z = 0)
    (hmul : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → φ (z * w) = φ z * φ w)
    (hadd : ∀ z w, ‖z‖ ^ p + ‖w‖ ^ p ≤ 1 → φ (z + w) = φ z + φ w) :
    (∀ z, ‖z‖ ≤ 1 → φ z = z) ∨ (∀ z, ‖z‖ ≤ 1 → φ z = starRingEnd ℂ z) := by
  -- Step 1: Scaling factor `c = 2^{-1/p} ∈ (0, 1)` forces full additivity on `B_1^ℂ`
  let c : ℝ := (2 : ℝ) ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hcp : c ^ p = (2 : ℝ)⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : -(1 / p) * p = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  have hc_norm : ‖(c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]; exact hc_le1
  have hφc_ne : φ (c : ℂ) ≠ 0 := by
    intro h0
    have := hinj (c : ℂ) hc_norm h0
    have : c = 0 := by exact_mod_cast this
    linarith
  have hadd_ball : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖z + w‖ ≤ 1 → φ (z + w) = φ z + φ w := by
    intro z w hz hw hzw
    have hsum : ‖(c : ℂ) * z‖ ^ p + ‖(c : ℂ) * w‖ ^ p ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        Real.mul_rpow hc_pos.le (norm_nonneg z), Real.mul_rpow hc_pos.le (norm_nonneg w), hcp]
      have hzp : ‖z‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg z) hz hp0.le
      have hwp : ‖w‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg w) hw hp0.le
      linarith
    have h1 : φ (c : ℂ) * φ (z + w) = φ (c : ℂ) * (φ z + φ w) := by
      calc φ (c : ℂ) * φ (z + w)
          = φ ((c : ℂ) * (z + w)) := (hmul (c : ℂ) (z + w) hc_norm hzw).symm
        _ = φ ((c : ℂ) * z + (c : ℂ) * w) := by ring_nf
        _ = φ ((c : ℂ) * z) + φ ((c : ℂ) * w) := hadd _ _ hsum
        _ = φ (c : ℂ) * φ z + φ (c : ℂ) * φ w := by
            rw [hmul (c : ℂ) z hc_norm hz, hmul (c : ℂ) w hc_norm hw]
        _ = φ (c : ℂ) * (φ z + φ w) := by ring
    exact mul_left_cancel₀ hφc_ne h1
  -- Step 2: `φ (1/2) = 1/2` and `φ ((1/2)^k * z) = (1/2)^k * φ z` on `B_1^ℂ`
  have hhalf_norm : ‖((2 : ℂ)⁻¹)‖ ≤ 1 := by norm_num
  have hφ_half : φ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h12 : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by ring
    have hsum := hadd_ball ((2 : ℂ)⁻¹) ((2 : ℂ)⁻¹) hhalf_norm hhalf_norm (by rw [h12]; norm_num)
    rw [h12, hone] at hsum
    -- `1 = φ(1/2) + φ(1/2)`
    have h2 : (2 : ℂ) * φ ((2 : ℂ)⁻¹) = 1 := by linear_combination -hsum
    calc φ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ * ((2 : ℂ) * φ ((2 : ℂ)⁻¹)) := by ring
      _ = (2 : ℂ)⁻¹ * 1 := by rw [h2]
      _ = (2 : ℂ)⁻¹ := mul_one _
  have hhalf_pow_norm : ∀ k : ℕ, ‖((2 : ℂ)⁻¹) ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hhalf_norm
  have hφ_half_pow : ∀ k : ℕ, φ (((2 : ℂ)⁻¹) ^ k) = ((2 : ℂ)⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simpa using hone
    | succ k ih =>
      rw [pow_succ, hmul _ _ (hhalf_pow_norm k) hhalf_norm, ih, hφ_half]
  -- Step 3: Scale-invariant extension `ψ : ℂ →+* ℂ` agreeing with `φ` on `B_1^ℂ`
  have hscale : ∀ (k : ℕ) (z : ℂ), ‖z‖ ≤ 1 →
      φ (((2 : ℂ)⁻¹) ^ k * z) = ((2 : ℂ)⁻¹) ^ k * φ z := fun k z hz => by
    rw [hmul _ _ (hhalf_pow_norm k) hz, hφ_half_pow]
  have hscale_eq : ∀ (k m : ℕ) (z : ℂ),
      ‖((2 : ℂ)⁻¹) ^ k * z‖ ≤ 1 → ‖((2 : ℂ)⁻¹) ^ m * z‖ ≤ 1 →
      (2 : ℂ) ^ k * φ (((2 : ℂ)⁻¹) ^ k * z) = (2 : ℂ) ^ m * φ (((2 : ℂ)⁻¹) ^ m * z) := by
    intro k m z hk hm
    have hkm : φ (((2 : ℂ)⁻¹) ^ (k + m) * z) = ((2 : ℂ)⁻¹) ^ m * φ (((2 : ℂ)⁻¹) ^ k * z) := by
      have : ((2 : ℂ)⁻¹) ^ (k + m) * z = ((2 : ℂ)⁻¹) ^ m * (((2 : ℂ)⁻¹) ^ k * z) := by
        rw [pow_add]; ring
      rw [this, hscale m _ hk]
    have hmk : φ (((2 : ℂ)⁻¹) ^ (k + m) * z) = ((2 : ℂ)⁻¹) ^ k * φ (((2 : ℂ)⁻¹) ^ m * z) := by
      have : ((2 : ℂ)⁻¹) ^ (k + m) * z = ((2 : ℂ)⁻¹) ^ k * (((2 : ℂ)⁻¹) ^ m * z) := by
        rw [pow_add]; ring
      rw [this, hscale k _ hm]
    have heq : ((2 : ℂ)⁻¹) ^ m * φ (((2 : ℂ)⁻¹) ^ k * z) =
        ((2 : ℂ)⁻¹) ^ k * φ (((2 : ℂ)⁻¹) ^ m * z) := hkm.symm.trans hmk
    have h2k : (2 : ℂ) ^ k * ((2 : ℂ)⁻¹) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h2m : (2 : ℂ) ^ m * ((2 : ℂ)⁻¹) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℂ) ^ k * φ (((2 : ℂ)⁻¹) ^ k * z)
        = (2 : ℂ) ^ k * ((2 : ℂ) ^ m * (((2 : ℂ)⁻¹) ^ m * φ (((2 : ℂ)⁻¹) ^ k * z))) := by
            rw [← mul_assoc ((2 : ℂ) ^ m), h2m, one_mul]
      _ = (2 : ℂ) ^ k * ((2 : ℂ) ^ m * (((2 : ℂ)⁻¹) ^ k * φ (((2 : ℂ)⁻¹) ^ m * z))) := by
            rw [heq]
      _ = ((2 : ℂ) ^ k * ((2 : ℂ)⁻¹) ^ k) * ((2 : ℂ) ^ m * φ (((2 : ℂ)⁻¹) ^ m * z)) := by ring
      _ = (2 : ℂ) ^ m * φ (((2 : ℂ)⁻¹) ^ m * z) := by rw [h2k, one_mul]
  let idx : ℂ → ℕ := fun z => Nat.ceil ‖z‖
  have hidx_bound : ∀ z : ℂ, ‖((2 : ℂ)⁻¹) ^ (idx z) * z‖ ≤ 1 := by
    intro z
    rw [norm_mul, norm_pow]
    have h2n : (‖z‖ : ℝ) ≤ (2 : ℝ) ^ (idx z) := by
      calc ‖z‖ ≤ (idx z : ℝ) := Nat.le_ceil ‖z‖
        _ ≤ (2 : ℝ) ^ (idx z) := by
            exact_mod_cast (Nat.lt_two_pow_self (n := idx z)).le
    have hnorm_half : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hnorm_half, inv_pow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (idx z) := by positivity
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h2n
  let ψ_fun : ℂ → ℂ := fun z => (2 : ℂ) ^ (idx z) * φ (((2 : ℂ)⁻¹) ^ (idx z) * z)
  have hψ_eq : ∀ (k : ℕ) (z : ℂ), ‖((2 : ℂ)⁻¹) ^ k * z‖ ≤ 1 →
      ψ_fun z = (2 : ℂ) ^ k * φ (((2 : ℂ)⁻¹) ^ k * z) := fun k z hk =>
    hscale_eq (idx z) k z (hidx_bound z) hk
  have hψ_ball : ∀ z : ℂ, ‖z‖ ≤ 1 → ψ_fun z = φ z := fun z hz => by
    have := hψ_eq 0 z (by simpa using hz)
    simpa using this
  let ψ : ℂ →+* ℂ :=
    { toFun := ψ_fun
      map_one' := by rw [hψ_ball 1 (by norm_num), hone]
      map_zero' := by rw [hψ_ball 0 (by norm_num), hzero]
      map_mul' := fun z w => by
        let k := idx z
        let m := idx w
        have hkm : ‖((2 : ℂ)⁻¹) ^ (k + m) * (z * w)‖ ≤ 1 := by
          have : ((2 : ℂ)⁻¹) ^ (k + m) * (z * w) =
              (((2 : ℂ)⁻¹) ^ k * z) * (((2 : ℂ)⁻¹) ^ m * w) := by rw [pow_add]; ring
          rw [this, norm_mul]
          calc ‖((2 : ℂ)⁻¹) ^ k * z‖ * ‖((2 : ℂ)⁻¹) ^ m * w‖
              ≤ 1 * 1 := mul_le_mul (hidx_bound z) (hidx_bound w) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        rw [hψ_eq (k + m) (z * w) hkm]
        have : ((2 : ℂ)⁻¹) ^ (k + m) * (z * w) =
            (((2 : ℂ)⁻¹) ^ k * z) * (((2 : ℂ)⁻¹) ^ m * w) := by rw [pow_add]; ring
        rw [this, hmul _ _ (hidx_bound z) (hidx_bound w), pow_add]
        dsimp [ψ_fun, k, m]; ring
      map_add' := fun z w => by
        let k := max (idx z) (idx w) + 1
        have hnorm_half : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
        have hle_half : ∀ u : ℂ, idx u + 1 ≤ k → ‖((2 : ℂ)⁻¹) ^ k * u‖ ≤ 2⁻¹ := by
          intro u hu
          have hstep : ‖((2 : ℂ)⁻¹) ^ (idx u) * u‖ ≤ 1 := hidx_bound u
          have hpow : k = (k - idx u) + idx u := (Nat.sub_add_cancel (by omega)).symm
          rw [hpow, pow_add, mul_assoc, norm_mul, norm_pow, hnorm_half]
          have hsub : 1 ≤ k - idx u := by omega
          have h2le : ((2 : ℝ)⁻¹) ^ (k - idx u) ≤ (2 : ℝ)⁻¹ := by
            calc ((2 : ℝ)⁻¹) ^ (k - idx u) ≤ ((2 : ℝ)⁻¹) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub
              _ = (2 : ℝ)⁻¹ := pow_one _
          calc ((2 : ℝ)⁻¹) ^ (k - idx u) * ‖((2 : ℂ)⁻¹) ^ (idx u) * u‖
              ≤ (2 : ℝ)⁻¹ * 1 := mul_le_mul h2le hstep (norm_nonneg _) (by norm_num)
            _ = (2 : ℝ)⁻¹ := mul_one _
        have hz_half := hle_half z (by omega)
        have hw_half := hle_half w (by omega)
        have hz1 : ‖((2 : ℂ)⁻¹) ^ k * z‖ ≤ 1 := hz_half.trans (by norm_num)
        have hw1 : ‖((2 : ℂ)⁻¹) ^ k * w‖ ≤ 1 := hw_half.trans (by norm_num)
        have hzw1 : ‖((2 : ℂ)⁻¹) ^ k * (z + w)‖ ≤ 1 := by
          rw [mul_add]
          exact (norm_add_le _ _).trans (by linarith)
        rw [hψ_eq k (z + w) hzw1, hψ_eq k z hz1, hψ_eq k w hw1, mul_add,
          hadd_ball _ _ hz1 hw1 (by rw [← mul_add]; exact hzw1)]
        ring }
  -- Step 4: Continuity of `ψ` on all of `ℂ` (locally equal to `2^k * φ((1/2)^k * ·)`)
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro z₀
    let k := idx z₀ + 2
    have hopen : IsOpen {z : ℂ | ‖z‖ < (2 : ℝ) ^ k} :=
      isOpen_lt continuous_norm continuous_const
    have hmem : z₀ ∈ {z : ℂ | ‖z‖ < (2 : ℝ) ^ k} := by
      show ‖z₀‖ < (2 : ℝ) ^ (idx z₀ + 2)
      calc ‖z₀‖ ≤ (idx z₀ : ℝ) := Nat.le_ceil ‖z₀‖
        _ < (2 : ℝ) ^ (idx z₀) := by exact_mod_cast Nat.lt_two_pow_self (n := idx z₀)
        _ < (2 : ℝ) ^ (idx z₀ + 2) := by
            apply pow_lt_pow_right₀ (by norm_num) (by omega)
    have hev : ψ =ᶠ[𝓝 z₀] (fun z => (2 : ℂ) ^ k * φ (((2 : ℂ)⁻¹) ^ k * z)) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hzk : ‖((2 : ℂ)⁻¹) ^ k * z‖ ≤ 1 := by
        rw [norm_mul, norm_pow]
        have hnorm_half : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
        rw [hnorm_half, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
        exact le_of_lt hz
      exact hψ_eq k z hzk
    exact (ContinuousAt.congr (by fun_prop) hev.symm)
  -- Step 5: Continuous ring hom `ψ : ℂ →+* ℂ` fixes `ℝ`, hence is `id` or `conj`
  have hψ_real : ∀ r : ℝ, ψ (r : ℂ) = (r : ℂ) := by
    have hq : ∀ q : ℚ, ψ ((q : ℝ) : ℂ) = ((q : ℝ) : ℂ) := fun q => by
      simp
    have hcont1 : Continuous (fun r : ℝ => ψ (r : ℂ)) := hψ_cont.comp Complex.continuous_ofReal
    have hcont2 : Continuous (fun r : ℝ => (r : ℂ)) := Complex.continuous_ofReal
    intro r
    exact congr_fun (Continuous.ext_on Rat.denseRange_cast hcont1 hcont2 (by
      rintro _ ⟨q, rfl⟩; exact hq q)) r
  have hI_sq : ψ Complex.I ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hI_cases : ψ Complex.I = Complex.I ∨ ψ Complex.I = -Complex.I := by
    have hfac : (ψ Complex.I - Complex.I) * (ψ Complex.I + Complex.I) = 0 := by
      linear_combination hI_sq - Complex.I_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  rcases hI_cases with hI | hI
  · left
    intro z hz
    rw [← hψ_ball z hz]
    change ψ z = z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hψ_real, hψ_real, hI, Complex.re_add_im]
  · right
    intro z hz
    rw [← hψ_ball z hz]
    change ψ z = starRingEnd ℂ z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hψ_real, hψ_real, hI]
    apply Complex.ext <;> simp

end AdelicPCM.MathlibCondensedAdeles
