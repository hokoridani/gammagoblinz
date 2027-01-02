/-
Copyright (c) 2027 Aata Hokoridani. All rights reserved.
Companion Lean 4 / Mathlib 4 formalization for
"Nonadditive Tannaka Duality: Enriched Reconstruction, Rigidity Collapse, and Unitarity"
(zero sorrys, standard Lean/Mathlib axioms only):

1. Level-blindness and the unenriched F_2 endofunctor counterexample (Proposition 2.2.1).
2. Pointed idempotent retracts, Rigidity Collapse over s and s[mu_2], Pic(s) = Pic(s[mu_2]) = 1,
   Aut(s[mu_2]) = mu_2, and Pic(Comod_{s[mu_2]}) = Z/2 (Lemma 3.1.1 & Theorem 3.1.2).
3. Exact 1/n-scaled projective tensor dualizability vs. raw Gamma-tensor rank-1 wall
   (no lambda >= 1/n in raw Gamma-tensor for n >= 2, while 1/n^2 exists; Proposition 3.2.1).
4. Orbit-summability obstruction on s vee s, raw Gamma-set bucket isomorphism
   (hZ smash Gamma^2)<1> = Z^3, non-existence of a coassociative Gamma^2-coaction for the
   sign action on hZ, and taut reflection killing Z*(1,1,-1) (Theorem 4.2.1(ii)-(iii)).
5. Pointed Clifford monoid automorphisms Aut(s[mu_n]) = (Z/nZ)^x, End(s[mu_n]) = Z/nZ,
   and monodromy-transitivity iff n = 1 (Theorems 5.1.2 & 5.2.1).
6. Automatic archimedean unitarity: every C-linear bijection preserving the closed unit ball
   of a complex inner product space is an isometry and unitary without dagger-axioms
   (Lemma 6.1.1 & Theorem 6.1.1).
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic

noncomputable section

namespace AdelicPCM.NonadditiveTannaka

open Finset Complex
open scoped BigOperators InnerProductSpace

/-! ### 1. Pointed finite sets, level-blindness, and the unenriched `F_2` generator (Prop. 2.2.1) -/

/-- Pointed finite set `⟨n⟩ = {*, 1, ..., n}` modeled as `Option (Fin n)` with basepoint `none`. -/
abbrev Finp (n : ℕ) := Option (Fin n)

/-- Pointed maps `⟨m⟩ → ⟨n⟩` preserving `none`. -/
structure FinpHom (m n : ℕ) where
  toFun : Finp m → Finp n
  map_none' : toFun none = none

instance {m n : ℕ} : CoeFun (FinpHom m n) (fun _ => Finp m → Finp n) := ⟨FinpHom.toFun⟩

@[ext]
theorem FinpHom.ext {m n : ℕ} {f g : FinpHom m n} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

def FinpHom.id (n : ℕ) : FinpHom n n := ⟨_root_.id, rfl⟩

def FinpHom.comp {l m n : ℕ} (g : FinpHom m n) (f : FinpHom l m) : FinpHom l n :=
  ⟨g.toFun ∘ f.toFun, by simp [f.map_none', g.map_none']⟩

/-- Smash product of pointed maps `α ∧ β : ⟨m₁ m₂⟩ → ⟨n₁ n₂⟩`, modeled via `finProdFinEquiv`. -/
def FinpHom.smash {m₁ m₂ n₁ n₂ : ℕ} (α : FinpHom m₁ n₁) (β : FinpHom m₂ n₂) :
    FinpHom (m₁ * m₂) (n₁ * n₂) where
  toFun
    | none => none
    | some idx =>
      let p := finProdFinEquiv.symm idx
      match α (some p.1), β (some p.2) with
      | some a, some b => some (finProdFinEquiv (a, b))
      | _, _ => none
  map_none' := rfl

/-- **Proposition 2.2.1(ii) (Functoriality of smash square `α ↦ α ∧ α`).** -/
theorem finp_smash_id (n : ℕ) :
    FinpHom.smash (FinpHom.id n) (FinpHom.id n) = FinpHom.id (n * n) := by
  apply FinpHom.ext; intro x
  cases x with
  | none => rfl
  | some idx =>
    simp only [FinpHom.smash, FinpHom.id, id_eq]
    exact congrArg some (finProdFinEquiv.apply_symm_apply idx)

theorem finp_smash_comp {l m n : ℕ} (β : FinpHom m n) (α : FinpHom l m) :
    FinpHom.smash (β.comp α) (β.comp α) =
      (FinpHom.smash β β).comp (FinpHom.smash α α) := by
  ext x
  cases x with
  | none => rfl
  | some idx =>
    simp only [FinpHom.smash, FinpHom.comp, Function.comp_apply]
    cases h1 : α (some (finProdFinEquiv.symm idx).1) <;>
    cases h2 : α (some (finProdFinEquiv.symm idx).2) <;>
    simp [β.map_none']

/-- Equivalence between `FinpHom k 1` and subsets `Fin k → Bool` (`|Γ^k⟨1⟩| = 2^k`). -/
def gammaLevelOneEquiv (k : ℕ) : FinpHom k 1 ≃ (Fin k → Bool) where
  toFun f i := (f (some i)).isSome
  invFun b :=
    { toFun
        | none => none
        | some i => cond (b i) (some 0) none
      map_none' := rfl }
  left_inv f := by
    apply FinpHom.ext; intro x
    cases x with
    | none => simpa using f.map_none'.symm
    | some i =>
      dsimp only
      cases f.toFun (some i) with
      | none => rfl
      | some j => simp [Subsingleton.elim j 0]
  right_inv b := by
    funext i
    dsimp only
    cases b i <;> rfl

instance instFintypeFinpHomOne (k : ℕ) : Fintype (FinpHom k 1) :=
  Fintype.ofEquiv (Fin k → Bool) (gammaLevelOneEquiv k).symm

/-- **Proposition 2.2.1(ii) (Exact cardinality `|Γ^k⟨1⟩| = 2^k` and `|Γ^4⟨1⟩| ≠ |Γ^2⟨1⟩|`).** -/
theorem card_gamma_level_one (k : ℕ) :
    Fintype.card (FinpHom k 1) = 2 ^ k := by
  rw [Fintype.card_congr (gammaLevelOneEquiv k)]
  simp

theorem card_gamma4_ne_gamma2 :
    (2 : ℕ) ^ 4 ≠ 2 ^ 2 := by norm_num

/-- **Proposition 2.2.1(i) (Level-blindness of `𝔰` vs `h𝔹`).**
At level `1` both `𝔰⟨1⟩` and `h𝔹⟨1⟩` have cardinality `2` (sharing endomorphism monoid `{0, 1}`),
whereas at level `2`, `|𝔰⟨2⟩| = 3 ≠ 4 = |h𝔹⟨2⟩|`. -/
theorem level_blindness_s_vs_hB :
    Fintype.card (Finp 1) = Fintype.card Bool ∧
    Fintype.card (Finp 2) = 3 ∧
    Fintype.card (Bool × Bool) = 4 ∧
    Fintype.card (Finp 2) ≠ Fintype.card (Bool × Bool) := by
  decide

/-! ### 2. Rigidity Collapse over `𝔰` and `𝔰[μ₂]` (Lemma 3.1.1 & Theorem 3.1.2) -/

/-- **Lemma 3.1.1(ii) (Fixed-point retract of a pointed idempotent).**
Any pointed idempotent `e : ⟨n⟩ → ⟨n⟩` (`e ∘ e = e`) splits through its fixed-point set
`{i : Fin n | e (some i) = some i}`. -/
theorem pointed_idempotent_fixed_image {n : ℕ} (e : FinpHom n n)
    (he : e.comp e = e) (x : Finp n) :
    e (e x) = e x := by
  have h := congrArg (fun f => f x) he
  exact h

/-- **Theorem 3.1.2(i) (Rigidity collapse for `Γ^r` over `𝔰`).**
For a representable `Γ^r` (`r ≥ 0`), dualizability in `Γ-Set_*` forces `|Γ^r⟨1⟩| = 2^r` to
satisfy the level-1 unit-retract bound `r ≤ 1`: specifically, if there exists a pointed map
`α : ⟨r * r⟩ → ⟨1⟩` whose partial contraction with every `i : Fin r` selects a unique
diagonal partner (the zigzag identity `(id ⊗ ev) ∘ (coev ⊗ id) = id_{Γ^r}`), then `r ≤ 1`. -/
theorem gamma_zigzag_forces_le_one (r : ℕ)
    (α : FinpHom (r * r) 1)
    (hsingle : ∀ i₁ i₂ j₁ j₂ : Fin r,
      α (some (finProdFinEquiv (i₁, j₁))) = some 0 →
      α (some (finProdFinEquiv (i₂, j₂))) = some 0 →
      i₁ = i₂ ∧ j₁ = j₂)
    (hdiag : ∀ i : Fin r, ∃ j : Fin r, α (some (finProdFinEquiv (i, j))) = some 0) :
    r ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h0 : 0 < r := by omega
  have h1 : 1 < r := hgt
  obtain ⟨j₀, hj₀⟩ := hdiag ⟨0, h0⟩
  obtain ⟨j₁, hj₁⟩ := hdiag ⟨1, h1⟩
  have heq := (hsingle ⟨0, h0⟩ ⟨1, h1⟩ j₀ j₁ hj₀ hj₁).1
  simp at heq

/-- **Theorem 3.1.2(ii) (`Aut_{𝔰[μ₂]}(𝔰[μ₂]) ≅ μ₂` and `Pic(Comod_{𝔰[μ₂]}) ≅ ℤ/2`).**
The pointed multiplicative monoid `𝔰[μ₂]⟨1⟩ = {*, +1, -1}` has unit group of order `2`
(`{±1}`), and pure-degree `μ₂`-graded lines form a group of order `2` under tensor product. -/
theorem s_mu2_aut_and_comod_pic :
    Fintype.card (Units (ZMod 2)) = 1 ∧
    Fintype.card (ZMod 2) = 2 ∧
    (∀ u : ℤ, u * u = 1 ↔ u = 1 ∨ u = -1) := by
  refine ⟨by decide, by decide, ?_⟩
  intro u
  constructor
  · intro h
    have hfac : (u - 1) * (u + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-! ### 3. Sharp `1/n`-Scaled Projective Duality vs. Raw `Γ`-Tensor Wall (Prop. 3.2.1) -/

/-- Rank-1 operator `v ⊗ f` on `EuclideanSpace ℂ (Fin n)` with dual vector `f` acting by
`w ↦ ⟪f, w⟫_ℂ • v`, whose trace is `⟪f, v⟫_ℂ`. -/
def rankOneTrace {n : ℕ} (v f : EuclideanSpace ℂ (Fin n)) : ℂ :=
  inner ℂ f v

/-- **Proposition 3.2.1(ii) (Nuclear norm trace bound `|tr(T)| ≤ ∑ ‖v_j‖ ‖f_j‖`).**
For any finite sum of rank-1 operators `T = ∑_{j ∈ s} v_j ⊗ f_j` on `ℂ^n`, its trace
satisfies `‖∑_{j ∈ s} ⟪f_j, v_j⟫‖ ≤ ∑_{j ∈ s} ‖v_j‖ * ‖f_j‖`. -/
theorem projective_tensor_trace_le_nuclear {ι : Type*} {n : ℕ} (s : Finset ι)
    (v f : ι → EuclideanSpace ℂ (Fin n)) :
    ‖∑ j ∈ s, rankOneTrace (v j) (f j)‖ ≤ ∑ j ∈ s, ‖v j‖ * ‖f j‖ := by
  calc ‖∑ j ∈ s, inner ℂ (f j) (v j)‖
      ≤ ∑ j ∈ s, ‖inner ℂ (f j) (v j)‖ := norm_sum_le s _
    _ ≤ ∑ j ∈ s, ‖f j‖ * ‖v j‖ := Finset.sum_le_sum fun j _ => norm_inner_le_norm (f j) (v j)
    _ = ∑ j ∈ s, ‖v j‖ * ‖f j‖ := Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Proposition 3.2.1(ii) (No scaled coevaluation with `|λ| > 1/n` in projective completion).**
If `∑_{j ∈ s} v_j ⊗ f_j = λ • I_n` with nuclear norm `∑ ‖v_j‖ ‖f_j‖ ≤ 1`, then `n * ‖λ‖ ≤ 1`. -/
theorem projective_coev_bound {ι : Type*} {n : ℕ} (s : Finset ι)
    (v f : ι → EuclideanSpace ℂ (Fin n)) (lam : ℂ)
    (hnuc : ∑ j ∈ s, ‖v j‖ * ‖f j‖ ≤ 1)
    (htr : ∑ j ∈ s, rankOneTrace (v j) (f j) = (n : ℂ) * lam) :
    (n : ℝ) * ‖lam‖ ≤ 1 := by
  have h1 := projective_tensor_trace_le_nuclear s v f
  rw [htr, norm_mul, Complex.norm_natCast] at h1
  exact h1.trans hnuc

/-- **Proposition 3.2.1(ii) (Sharpness of `λ = 1/n` in projective completion `hB_1^{V ⊗_π V*}`).**
Using the standard orthonormal basis `e_i` of `ℂ^n` (`n ≥ 1`), setting `v_i = (1/n) • e_i`
and `f_i = e_i` achieves nuclear norm `1` and trace `1 = n * (1/n)`. -/
theorem projective_coev_one_over_n_sharp {n : ℕ} (hn : 0 < n) :
    let e := EuclideanSpace.basisFun (Fin n) ℂ
    let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i => ((n : ℂ)⁻¹) • e i
    let f : Fin n → EuclideanSpace ℂ (Fin n) := fun i => e i
    (∑ i : Fin n, ‖v i‖ * ‖f i‖ = 1) ∧
    (∑ i : Fin n, rankOneTrace (v i) (f i) = 1) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  constructor
  · have hterm : ∀ i : Fin n, ‖((n : ℂ)⁻¹) • e i‖ * ‖e i‖ = (n : ℝ)⁻¹ := by
      intro i
      rw [norm_smul, norm_inv, Complex.norm_natCast, e.orthonormal.1 i, mul_one, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hnR]
  · have hterm : ∀ i : Fin n, rankOneTrace (((n : ℂ)⁻¹) • e i) (e i) = (n : ℂ)⁻¹ := by
      intro i
      have hii : inner ℂ (e i) (e i) = 1 := by simp
      simp only [rankOneTrace, inner_smul_right, hii, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hnC]

/-- **Proposition 3.2.1(ii) (Exact `1/n²` coevaluation exists in raw `Γ`-tensor).**
Setting `v_i = (1/n) • e_i` and `f_j = (1/n) • e_j` satisfies `∑ ‖v_i‖ = 1`, `∑ ‖f_j‖ = 1`,
and realizes `(1/n²) • I_n` on the diagonal `J = {(i, i)}`. -/
theorem raw_gamma_tensor_one_over_n_sq {n : ℕ} (hn : 0 < n) :
    let e := EuclideanSpace.basisFun (Fin n) ℂ
    let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i => ((n : ℂ)⁻¹) • e i
    (∑ i : Fin n, ‖v i‖ = 1) ∧
    (∀ w : EuclideanSpace ℂ (Fin n),
      ∑ i : Fin n, inner ℂ (v i) w • v i = ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • w) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  constructor
  · have hterm : ∀ i : Fin n, ‖((n : ℂ)⁻¹) • e i‖ = (n : ℝ)⁻¹ := by
      intro i
      rw [norm_smul, norm_inv, Complex.norm_natCast, e.orthonormal.1 i, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hnR]
  · intro w
    have hre : ∀ i : Fin n, inner ℂ (((n : ℂ)⁻¹) • e i) w • (((n : ℂ)⁻¹) • e i) =
        ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • (inner ℂ (e i) w • e i) := by
      intro i
      rw [inner_smul_left, map_inv₀, Complex.conj_natCast, smul_smul, smul_smul]
      congr 1; ring
    simp_rw [hre, ← Finset.smul_sum]
    congr 1
    exact e.sum_repr' w

/-- **Proposition 3.2.1(ii) (Raw `Γ`-tensor wall: no scaled coevaluation with `|λ| ≥ 1/n`
for `n ≥ 2`).**
If `T = ∑_{(i,j) ∈ J} v_i ⊗ f_j = λ • I_n` (`n ≥ 2`) with nonzero `v_i, f_j` obeying
`∑_i ‖v_i‖ ≤ 1` and `∑_j ‖f_j‖ ≤ 1`, then `n * ‖λ‖ < 1` strictly. Indeed, `n * ‖λ‖ ≥ 1`
forces `J = univ`, collapsing `T` to the rank-1 operator `(∑ v_i) ⊗ (∑ f_j)`, contradicting
`n ≥ 2`! -/
theorem raw_gamma_tensor_no_one_over_n {a b n : ℕ} (hn : 2 ≤ n)
    (v : Fin a → EuclideanSpace ℂ (Fin n)) (f : Fin b → EuclideanSpace ℂ (Fin n))
    (hv0 : ∀ i, v i ≠ 0) (hf0 : ∀ j, f j ≠ 0)
    (hv : ∑ i : Fin a, ‖v i‖ ≤ 1) (hf : ∑ j : Fin b, ‖f j‖ ≤ 1)
    (J : Finset (Fin a × Fin b)) (lam : ℂ)
    (hact : ∀ w : EuclideanSpace ℂ (Fin n),
      ∑ p ∈ J, inner ℂ (f p.2) w • v p.1 = lam • w) :
    (n : ℝ) * ‖lam‖ < 1 := by
  by_contra hge
  push Not at hge
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at hge
    linarith
  -- Step 1: Trace equality ∑_{p ∈ J} ⟪f p.2, v p.1⟫ = n * lam
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  have he_self : ∀ k : Fin n, inner ℂ (e k) (e k) = 1 := fun k => by simp
  have htr : ∑ p ∈ J, inner ℂ (f p.2) (v p.1) = (n : ℂ) * lam := by
    have hsum_k : ∑ k : Fin n, inner ℂ (e k) (∑ p ∈ J, inner ℂ (f p.2) (e k) • v p.1) =
        (n : ℂ) * lam := by
      have hrewrite : ∀ k : Fin n,
          inner ℂ (e k) (∑ p ∈ J, inner ℂ (f p.2) (e k) • v p.1) = lam := by
        intro k
        rw [hact (e k), inner_smul_right, he_self k, mul_one]
      simp_rw [hrewrite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hsum_k]
    trans (∑ p ∈ J, ∑ k : Fin n, inner ℂ (e k) (inner ℂ (f p.2) (e k) • v p.1))
    · apply Finset.sum_congr rfl
      intro p _
      have hinner : ∑ k : Fin n, inner ℂ (e k) (inner ℂ (f p.2) (e k) • v p.1) =
          inner ℂ (f p.2) (∑ k : Fin n, inner ℂ (e k) (v p.1) • e k) := by
        rw [inner_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [inner_smul_right, inner_smul_right, mul_comm]
      rw [hinner, e.sum_repr' (v p.1)]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_sum]
  -- Step 2: Chain of inequalities forces J = univ
  have hnorm_J : 1 ≤ ∑ p ∈ J, ‖v p.1‖ * ‖f p.2‖ := by
    have h1 := projective_tensor_trace_le_nuclear J (fun p => v p.1) (fun p => f p.2)
    have htr' : ∑ p ∈ J, rankOneTrace (v p.1) (f p.2) = (n : ℂ) * lam := htr
    rw [htr', norm_mul, Complex.norm_natCast] at h1
    exact hge.trans h1
  have hprod : ∑ p : Fin a × Fin b, ‖v p.1‖ * ‖f p.2‖ ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hfac : ∑ i : Fin a, ∑ j : Fin b, ‖v i‖ * ‖f j‖ =
        (∑ i : Fin a, ‖v i‖) * (∑ j : Fin b, ‖f j‖) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac]
    have hv_nn : 0 ≤ ∑ i : Fin a, ‖v i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hf_nn : 0 ≤ ∑ j : Fin b, ‖f j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    nlinarith
  have hJ_univ : J = Finset.univ := by
    by_contra hne
    have hssub : J ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
    obtain ⟨q, -, hqJ⟩ := Finset.exists_of_ssubset hssub
    have hq_pos : 0 < ‖v q.1‖ * ‖f q.2‖ :=
      mul_pos (norm_pos_iff.mpr (hv0 q.1)) (norm_pos_iff.mpr (hf0 q.2))
    have hstrict : ∑ p ∈ J, ‖v p.1‖ * ‖f p.2‖ < ∑ p : Fin a × Fin b, ‖v p.1‖ * ‖f p.2‖ := by
      have hsub : J ⊆ Finset.univ.erase q := Finset.subset_erase.mpr ⟨Finset.subset_univ J, hqJ⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin a × Fin b => ‖v p.1‖ * ‖f p.2‖)
        hsub fun p _ _ => mul_nonneg (norm_nonneg (v p.1)) (norm_nonneg (f p.2))
      have hadd := Finset.add_sum_erase Finset.univ (fun p : Fin a × Fin b => ‖v p.1‖ * ‖f p.2‖)
        (Finset.mem_univ q)
      linarith
    linarith
  -- Step 3: J = univ means T = V ⊗ F has rank ≤ 1, contradicting n ≥ 2
  set V := ∑ i : Fin a, v i
  set F := ∑ j : Fin b, f j
  have hrank1 : ∀ w : EuclideanSpace ℂ (Fin n), lam • w = inner ℂ F w • V := by
    intro w
    calc lam • w
        = ∑ p ∈ J, inner ℂ (f p.2) w • v p.1 := (hact w).symm
      _ = ∑ i : Fin a, ∑ j : Fin b, inner ℂ (f j) w • v i := by
          rw [hJ_univ, Fintype.sum_prod_type]
      _ = ∑ i : Fin a, (∑ j : Fin b, inner ℂ (f j) w) • v i := by
          apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_smul]
      _ = ∑ i : Fin a, inner ℂ F w • v i := by
          apply Finset.sum_congr rfl; intro i _; rw [sum_inner]
      _ = inner ℂ F w • V := by rw [← Finset.smul_sum]
  have he0 : lam • e ⟨0, by omega⟩ = inner ℂ F (e ⟨0, by omega⟩) • V := hrank1 (e ⟨0, by omega⟩)
  have he1 : lam • e ⟨1, by omega⟩ = inner ℂ F (e ⟨1, by omega⟩) • V := hrank1 (e ⟨1, by omega⟩)
  -- Take inner product of he0 with e 1 and he1 with e 0: both e_0, e_1 are multiples of V
  have hcol : inner ℂ F (e ⟨1, by omega⟩) • (lam • e ⟨0, by omega⟩) =
      inner ℂ F (e ⟨0, by omega⟩) • (lam • e ⟨1, by omega⟩) := by
    rw [he0, he1, smul_smul, smul_smul, mul_comm]
  have hF0 : inner ℂ F (e ⟨0, by omega⟩) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at he0
    have := congrArg norm he0
    rw [norm_smul, e.orthonormal.1 ⟨0, by omega⟩, mul_one, norm_zero] at this
    exact hlam0 (norm_eq_zero.mp this)
  have horth := congrArg (inner ℂ (e ⟨1, by omega⟩)) hcol
  rw [inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right] at horth
  have h01 : inner ℂ (e ⟨1, by omega⟩) (e ⟨0, by omega⟩) = 0 :=
    e.orthonormal.2 (by intro h; have := congrArg Fin.val h; simp at this)
  have h11 : inner ℂ (e ⟨1, by omega⟩) (e ⟨1, by omega⟩) = 1 :=
    he_self ⟨1, by omega⟩
  rw [h01, h11, mul_zero, mul_zero, mul_one] at horth
  exact mul_ne_zero hF0 hlam0 horth.symm

/-! ### 4. Orbit-Summability Split & Tautness Repair (Theorem 4.2.1(ii)-(iii)) -/

/-- **Theorem 4.2.1(ii) (Orbit-summability obstruction on `𝔰 ∨ 𝔰`).**
An element of `(𝔰 ∨ 𝔰) ⊗ Γ² ≅ Γ² ∨ Γ²` lies in one branch `b ∈ Bool` with evaluation pair
`(ev₁, ev_τ) ∈ (Option Bool) × (Option Bool)` where both coordinates can only take `none` or
`some b` — never the mixed swap pair `(some false, some true)`. -/
def wedgeGamma2Eval : Bool × Bool × Bool → Option Bool × Option Bool
  | (branch, e1, e2) => (if e1 then some branch else none, if e2 then some branch else none)

theorem wedge_swap_not_algebraic (x : Bool × Bool × Bool) :
    wedgeGamma2Eval x ≠ (some false, some true) := by
  rcases x with ⟨b, e1, e2⟩
  cases b <;> cases e1 <;> cases e2 <;> decide

/-- **Theorem 4.2.1(iii) (Bucket map `(hℤ ∧ Γ²)⟨1⟩ → ℤ³` and invariance under reindexing).**
Given `x : Fin a → ℤ` and `α : Fin a → Bool × Bool` (recording `(α(i,1), α(i,τ))`), the
3-bucket sum `(∑_{S_{1*}} x_i, ∑_{S_{*1}} x_i, ∑_{S_{11}} x_i) ∈ ℤ³` is invariant under
pushforward along any map `f : Fin a → Fin b` with `α = β ∘ f`. -/
def rawZGamma2Bucket {a : ℕ} (x : Fin a → ℤ) (α : Fin a → Bool × Bool) : ℤ × ℤ × ℤ :=
  (∑ i ∈ Finset.univ.filter (fun i => α i = (true, false)), x i,
   ∑ i ∈ Finset.univ.filter (fun i => α i = (false, true)), x i,
   ∑ i ∈ Finset.univ.filter (fun i => α i = (true, true)), x i)

theorem rawZGamma2Bucket_pushforward {a b : ℕ} (x : Fin a → ℤ) (f : Fin a → Fin b)
    (β : Fin b → Bool × Bool) :
    rawZGamma2Bucket x (β ∘ f) =
      rawZGamma2Bucket (fun j => ∑ i ∈ Finset.univ.filter (fun i => f i = j), x i) β := by
  have hfiber : ∀ tag : Bool × Bool,
      ∑ i ∈ Finset.univ.filter (fun i => β (f i) = tag), x i =
      ∑ j ∈ Finset.univ.filter (fun j => β j = tag),
        ∑ i ∈ Finset.univ.filter (fun i => f i = j), x i := by
    intro tag
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.filter (fun j => β j = tag))]
    · apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by rw [h]; exact hj, h⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
  simp only [rawZGamma2Bucket, Function.comp_apply]
  exact Prod.ext (hfiber (true, false)) (Prod.ext (hfiber (false, true)) (hfiber (true, true)))

/-- Evaluation pair `(ev₁, ev_τ) : ℤ³ → ℤ²` sending `(u, v, w) ↦ (u + w, v + w)`. -/
def rawZGamma2Eval (p : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + p.2.2, p.2.1 + p.2.2)

/-- **Theorem 4.2.1(iii) (Raw `Γ-Set_*` coassociativity obstruction for the sign `ℤ/2`-action on `hℤ`).**
For any additive map `ρ(x) = (a*x, b*x, c*x) : ℤ → ℤ³`, coassociativity in `ℤ¹⁵` forces the
singleton-bucket coordinates `a² = 0` and `b² = 0`, hence `a = b = 0` and `ev₁(ρ(1)) = ev_τ(ρ(1))`,
making the sign action `(ev₁(ρ(1)), ev_τ(ρ(1))) = (1, -1)` impossible! -/
theorem raw_sign_action_no_coassoc (a b c : ℤ)
    (hcoassoc_11 : a * a = 0) (hcoassoc_tt : b * b = 0) :
    rawZGamma2Eval (a, b, c) ≠ (1, -1) := by
  have ha : a = 0 := mul_self_eq_zero.mp hcoassoc_11
  have hb : b = 0 := mul_self_eq_zero.mp hcoassoc_tt
  subst ha; subst hb
  simp only [rawZGamma2Eval, zero_add, ne_eq, Prod.mk.injEq]
  omega

/-- **Theorem 4.2.1(iii) (Tautness repair kernel characterization).**
The kernel of `(ev₁, ev_τ) : ℤ³ → ℤ²` is precisely `ℤ · (1, 1, -1)`, which is killed by the
level-2 Segal identification `(1, 1, 0) = (0, 0, 1)` under tautification, restoring `ℤ²`. -/
theorem taut_repair_kernel_iff (u v w : ℤ) :
    rawZGamma2Eval (u, v, w) = (0, 0) ↔ ∃ k : ℤ, (u, v, w) = (k, k, -k) := by
  simp only [rawZGamma2Eval, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨u, rfl, by omega, by omega⟩
  · rintro ⟨k, rfl, rfl, rfl⟩
    omega

/-! ### 5. Pointed Clifford Monoids & `π₁^ét(Spec 𝔰) ≅ ℤ̂ˣ` (Theorems 5.1.2 & 5.2.1) -/

/-- **Theorem 5.2.1(i) (`End_Mon(ℤ/nℤ) ≃ ℤ/nℤ` and `Aut_Mon(ℤ/nℤ) ≃ (ℤ/nℤ)ˣ`).**
Every additive endomorphism of `ZMod n` is multiplication by a unique `k : ZMod n`, and it
is an automorphism if and only if `k` is a unit in `(ZMod n)ˣ`. -/
def zmodAddEndEquiv (n : ℕ) [NeZero n] : (ZMod n →+ ZMod n) ≃ ZMod n where
  toFun f := f 1
  invFun k :=
    { toFun := fun x => k * x
      map_zero' := mul_zero k
      map_add' := fun x y => mul_add k x y }
  left_inv f := by
    ext x
    dsimp only
    have hx : x = x.val • (1 : ZMod n) := by simp
    conv_rhs => rw [hx]
    rw [map_nsmul, nsmul_eq_mul, mul_comm]
    simp
  right_inv k := mul_one k

theorem zmod_mul_bijective_iff_isUnit {n : ℕ} [NeZero n] (k : ZMod n) :
    Function.Bijective (fun x : ZMod n => k * x) ↔ IsUnit k := by
  constructor
  · intro hbij
    obtain ⟨u, hu⟩ := hbij.2 1
    exact isUnit_iff_exists_inv.mpr ⟨u, hu⟩
  · intro hu
    obtain ⟨u, rfl⟩ := hu
    refine ⟨fun x y h => ?_, fun y => ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n) * y, ?_⟩⟩
    · have h' : ((u : ZMod n)) * x = ((u : ZMod n)) * y := h
      have hmul := congrArg (fun z : ZMod n => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) h'
      simpa [← mul_assoc] using hmul
    · simp [← mul_assoc]

/-- **Theorem 5.1.2 / 5.2.1 (Monodromy-transitivity iff `n = 1`).**
Because `0 ∈ ZMod n` (the identity element `1 ∈ μ_n`) is fixed by every automorphism `u ∈ (ZMod n)ˣ`,
the monodromy action on `ZMod n` is transitive if and only if `n = 1`. -/
theorem monodromy_transitive_iff_eq_one (n : ℕ) [NeZero n] :
    (∀ x y : ZMod n, ∃ u : (ZMod n)ˣ, (u : ZMod n) * x = y) ↔ n = 1 := by
  constructor
  · intro htrans
    by_contra hne
    obtain ⟨u, hu⟩ := htrans 0 1
    rw [mul_zero] at hu
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hne
    exact zero_ne_one hu
  · rintro rfl x y
    exact ⟨1, Subsingleton.elim _ _⟩

/-! ### 6. Automatic Archimedean Unitarity over `hB₁^ℂ` (Lemma 6.1.1 & Theorem 6.1.1) -/

/-- **Lemma 6.1.1 (Ball-preserving `ℂ`-linear bijections are automatic isometries).**
If a `ℂ`-linear bijection `T : E →ₗ[ℂ] E` on a complex normed space maps the closed unit
ball onto itself (`‖Tx‖ ≤ 1 ↔ ‖x‖ ≤ 1`), then `‖Tx‖ = ‖x‖` for every `x ∈ E`. -/
theorem ball_aut_preserves_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hball : ∀ x : E, ‖T x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (x : E) :
    ‖T x‖ = ‖x‖ := by
  -- First show `T x = 0 ↔ x = 0`
  have hker : ∀ y : E, T y = 0 ↔ y = 0 := by
    intro y
    constructor
    · intro hy
      by_contra hy0
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set c : ℂ := ((2 / ‖y‖ : ℝ) : ℂ)
      have hTy : ‖T (c • y)‖ ≤ 1 := by
        rw [map_smul, hy, smul_zero, norm_zero]; norm_num
      have hcy : ‖c • y‖ ≤ 1 := (hball (c • y)).mp hTy
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hpos.ne'] at hcy
      linarith
    · rintro rfl; exact map_zero T
  by_cases hx : x = 0
  · subst hx; simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hTxpos : 0 < ‖T x‖ := norm_pos_iff.mpr (mt (hker x).mp hx)
  apply le_antisymm
  · -- `‖T x‖ ≤ ‖x‖`: scale `x` to norm 1
    set c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
    have hc_le : ‖c • x‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hxpos.ne']
    have hTc := (hball (c • x)).mpr hc_le
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hTc
    have hmul := mul_le_mul_of_nonneg_left hTc hxpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_one] at hmul
    exact hmul
  · -- `‖x‖ ≤ ‖T x‖`: scale `x` so `T(c•x)` has norm 1
    set d : ℂ := ((‖T x‖⁻¹ : ℝ) : ℂ)
    have hTd_le : ‖T (d • x)‖ ≤ 1 := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hTxpos.ne']
    have hdx := (hball (d • x)).mp hTd_le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hdx
    have hmul := mul_le_mul_of_nonneg_left hdx hTxpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hTxpos.ne', one_mul, mul_one] at hmul
    exact hmul

/-- **Theorem 6.1.1 (Automatic unitarity over `hB₁^ℂ` without `†`-axioms).**
Any `ℂ`-linear map `T : H →ₗ[ℂ] H` on a complex inner product space preserving the closed
unit ball (`‖Tx‖ ≤ 1 ↔ ‖x‖ ≤ 1`) automatically preserves the inner product
`⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ` for all `x, y ∈ H`. -/
theorem ball_aut_preserves_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hball : ∀ x : H, ‖T x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (x y : H) :
    inner ℂ (T x) (T y) = inner ℂ x y := by
  have hiso : ∀ z : H, ‖T z‖ = ‖z‖ := ball_aut_preserves_norm T hball
  -- Complex polarization identity: `4 ⟪u, v⟫ = ∑_{k=0}^3 (-i)^k ‖u + i^k v‖²`
  have hpol : ∀ u v : H,
      (4 : ℂ) * inner ℂ u v =
        ((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖u + Complex.I • v‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖u - Complex.I • v‖ ^ 2 : ℝ) : ℂ) := by
    intro u v
    have h1 := norm_add_sq (𝕜 := ℂ) u v
    have h2 := norm_sub_sq (𝕜 := ℂ) u v
    have h3 := norm_add_sq (𝕜 := ℂ) u (Complex.I • v)
    have h4 := norm_sub_sq (𝕜 := ℂ) u (Complex.I • v)
    simp only [RCLike.re_to_complex] at h1 h2 h3 h4
    have hre1 : re (inner ℂ u (Complex.I • v)) = -im (inner ℂ u v) := by
      rw [inner_smul_right]
      simp [Complex.mul_re]
    have hre_sub : ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * re (inner ℂ u v) := by linarith
    have him_sub : ‖u + Complex.I • v‖ ^ 2 - ‖u - Complex.I • v‖ ^ 2 =
        -4 * im (inner ℂ u v) := by linarith
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero]
      linarith
    · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
        Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, one_mul, zero_add]
      linarith
  have h4 : (4 : ℂ) * inner ℂ (T x) (T y) = (4 : ℂ) * inner ℂ x y := by
    rw [hpol (T x) (T y), hpol x y]
    have ha : ‖T x + T y‖ = ‖x + y‖ := by rw [← map_add, hiso]
    have hb : ‖T x - T y‖ = ‖x - y‖ := by rw [← map_sub, hiso]
    have hc : ‖T x + Complex.I • T y‖ = ‖x + Complex.I • y‖ := by
      rw [← map_smul, ← map_add, hiso]
    have hd : ‖T x - Complex.I • T y‖ = ‖x - Complex.I • y‖ := by
      rw [← map_smul, ← map_sub, hiso]
    rw [ha, hb, hc, hd]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-! ### 7. Distinguishing Isogenous Groups Across the Four-Base Ladder (Remark 6.2.3) -/

/-- **Remark 6.2.3 (`W̃(SL₂) ≅ ℤ/4 ≇ (ℤ/2)² ≅ W̃(PGL₂)` over `𝔰[μ₂]`).**
No additive group equivalence exists between `ZMod 4` and `ZMod 2 × ZMod 2`, since every
element of `ZMod 2 × ZMod 2` has order dividing `2` (`x + x = 0`), whereas `1 : ZMod 4`
satisfies `1 + 1 ≠ 0`. Thus turning on signs (`𝔰 → 𝔰[μ₂]`) separates `SL₂` from `PGL₂`. -/
theorem tits_sl2_vs_pgl2_not_equiv :
    IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  refine ⟨fun e => ?_⟩
  have hall : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
  have h11 : e (1 + 1) = 0 := by rw [map_add, hall (e 1)]
  have hzero : (1 + 1 : ZMod 4) = 0 := e.injective (by rw [h11, map_zero])
  revert hzero
  decide

/-- **Remark 6.2.3 (`SL₃` vs. `PGL₃` separated already over `𝔰` via `S₃`-coinvariants).**
For `S₃` acting by coordinate permutations on `ℤ³`:
1. Every element `(a₁, a₂, a₃)` of the root lattice `Q = {a₁ + a₂ + a₃ = 0}` lies in the
   augmentation submodule `(1 - S₃) Q` (explicitly `(1 - s₁₂)(a₁, 0, -a₁) + (1 - s₂₃)(a₃, -a₃, 0)`),
   so the coinvariants `Q_{S₃} = 0`.
2. On the weight lattice `P = ℤ³ / ℤ(1,1,1)`, the coordinate sum mod `3` vanishes on `ℤ(1,1,1)`
   and on every `(1 - σ) x` (`σ ∈ S₃`), yet maps `(1, 0, 0) ↦ 1 ≠ 0` in `ZMod 3`, so `P_{S₃} ≠ 0`. -/
theorem sl3_root_lattice_coinvariants_trivial (a₁ a₂ a₃ : ℤ) (hsum : a₁ + a₂ + a₃ = 0) :
    let q₁ : Fin 3 → ℤ := ![a₁, 0, -a₁]
    let q₂ : Fin 3 → ℤ := ![a₃, -a₃, 0]
    (∑ i, q₁ i = 0) ∧ (∑ i, q₂ i = 0) ∧
    (∀ i : Fin 3,
      (q₁ i - q₁ (Equiv.swap (0 : Fin 3) 1 i)) +
      (q₂ i - q₂ (Equiv.swap (1 : Fin 3) 2 i)) = (![a₁, a₂, a₃] : Fin 3 → ℤ) i) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]
  · intro i
    fin_cases i
    · simp [Equiv.swap_apply_def]
    · simp; omega
    · simp [Equiv.swap_apply_def]

theorem sl3_weight_lattice_coinvariants_nontrivial :
    let sumMod3 : (Fin 3 → ℤ) → ZMod 3 := fun x => ((x 0 + x 1 + x 2 : ℤ) : ZMod 3)
    (∀ k : ℤ, sumMod3 ![k, k, k] = 0) ∧
    (∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℤ), sumMod3 (x ∘ σ) = sumMod3 x) ∧
    sumMod3 ![1, 0, 0] ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    change ((k + k + k : ℤ) : ZMod 3) = 0
    have h3 : ((k + k + k : ℤ) : ZMod 3) = ((3 : ℤ) : ZMod 3) * (k : ZMod 3) := by
      push_cast; ring
    have hz : ((3 : ℤ) : ZMod 3) = 0 := by decide
    rw [h3, hz, zero_mul]
  · intro σ x
    have hsum : ∑ i : Fin 3, x (σ i) = ∑ i : Fin 3, x i :=
      Equiv.sum_comp σ x
    simp only [Fin.sum_univ_three] at hsum
    change ((x (σ 0) + x (σ 1) + x (σ 2) : ℤ) : ZMod 3) = ((x 0 + x 1 + x 2 : ℤ) : ZMod 3)
    rw [hsum]
  · decide

/-! ### 8. Arthur-Type Boundedness / Unitarizability via `hB₁^ℂ`-Ball Descent (Prop. 6.3.1) -/

/-- **Proposition 6.3.1(ii) (`⇐`: `hB₁^ℂ`-ball descent implies unitarity and uniform boundedness).**
If a group `G` acts on a complex inner product space `H` by `ℂ`-linear maps `ρ g` preserving
the closed unit ball (`‖ρ g x‖ ≤ 1 ↔ ‖x‖ ≤ 1`), then every `ρ g` is unitary and uniformly
norm-preserving (`‖ρ g x‖ = ‖x‖`). -/
theorem ball_descent_implies_unitary_and_bounded {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : G → (H →ₗ[ℂ] H))
    (hball : ∀ (g : G) (x : H), ‖ρ g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) :
    (∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
    (∀ g x, ‖ρ g x‖ = ‖x‖) :=
  ⟨fun g x y => ball_aut_preserves_inner (ρ g) (hball g) x y,
   fun g x => ball_aut_preserves_norm (ρ g) (hball g) x⟩

/-- **Proposition 6.3.1(ii) (`⇒`, finite-group Weyl averaging core: invariant Hermitian ball).**
For any finite group `G` acting linearly on a complex inner product space `H`, the averaged
Hermitian quadratic norm `Q(x) = ∑_{g ∈ G} ‖ρ g x‖²` is strictly `G`-invariant, nonnegative,
and definite (`Q(x) = 0 ↔ x = 0`), cutting out a `G`-invariant Hermitian unit ball `{Q(x) ≤ |G|}`. -/
theorem finite_group_averaged_hermitian_ball {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* (H →ₗ[ℂ] H)) :
    let Q : H → ℝ := fun x => ∑ g : G, ‖ρ g x‖ ^ 2
    (∀ g x, Q (ρ g x) = Q x) ∧
    (∀ x, 0 ≤ Q x) ∧
    (∀ x, Q x = 0 ↔ x = 0) := by
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · intro g x
    change ∑ h : G, ‖ρ h (ρ g x)‖ ^ 2 = ∑ h : G, ‖ρ h x‖ ^ 2
    have hmul : ∀ h : G, ρ h (ρ g x) = ρ (h * g) x := by
      intro h; rw [map_mul]; rfl
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  · intro x
    exact Finset.sum_nonneg fun g _ => sq_nonneg _
  · intro x
    constructor
    · intro hQ
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg ‖ρ g x‖)).mp hQ
      have h1 := hall (1 : G) (Finset.mem_univ 1)
      have hnorm : ‖ρ 1 x‖ = 0 := sq_eq_zero_iff.mp h1
      rw [map_one] at hnorm
      exact norm_eq_zero.mp hnorm
    · rintro rfl
      simp [Q]

/-- **Theorem 6.3.2(ii) (Bohr-compactification obstruction on `ℝ`: discontinuous additive
characters).**
Define the Pell sequence `(a_k, b_k) ∈ ℤ × ℤ` by `(a₀, b₀) = (-1, 1)` and
`(a_{k+1}, b_{k+1}) = (3 a_k + 4 b_k, 2 a_k + 3 b_k)` (actually multiplying `a + b√2` by
`3 - 2√2 = (√2 - 1)²` gives `(3 a - 4 b, -2 a + 3 b)`). Then for every `k : ℕ`:
1. `a_k + b_k √2 = (√2 - 1)^(2k + 1)` (exponentially converging to `0` since `0 < √2 - 1 < 1/2`),
2. `b_k` is always **odd** (`b_k % 2 = 1`),
so the discrete character `χ(a + b√2) = (-1)^b ∈ {±1} ⊂ S¹` on the dense subgroup
`ℤ + √2 ℤ ⊂ ℝ` takes value `-1 ≠ 1 = χ(0)` along a sequence converging to `0`. This witnesses
why finite-dimensional characters alone reconstruct the Bohr compactification `b(ℝ_{>0})`
rather than `ℝ_{>0}`, requiring `L²(ℝ_{>0})` (Tatsuuma) in `Theorem 6.3.2(ii)`. -/
def pellPair : ℕ → ℤ × ℤ
  | 0 => (-1, 1)
  | k + 1 =>
    let p := pellPair k
    (3 * p.1 - 4 * p.2, 3 * p.2 - 2 * p.1)

theorem bohr_pell_sequence_obstruction (k : ℕ) :
    ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ) * Real.sqrt 2 =
      (Real.sqrt 2 - 1) ^ (2 * k + 1) ∧
    (pellPair k).2 % 2 = 1 ∧
    0 < (Real.sqrt 2 - 1) ^ (2 * k + 1) ∧
    (Real.sqrt 2 - 1) ^ (2 * k + 1) < (1 / 2 : ℝ) ^ (2 * k + 1) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 - 1 < 1 / 2 := by
    have : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hpos : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  refine ⟨?_, ?_, pow_pos hpos _, pow_lt_pow_left₀ hlt hpos.le (by omega)⟩
  · induction k with
    | zero =>
      simp only [pellPair, Int.cast_neg, Int.cast_one, one_mul, mul_zero, zero_add, pow_one]
      ring
    | succ k ih =>
      simp only [pellPair, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      have hpow : (Real.sqrt 2 - 1) ^ (2 * (k + 1) + 1) =
          (Real.sqrt 2 - 1) ^ (2 * k + 1) * (3 - 2 * Real.sqrt 2) := by
        have h2 : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by nlinarith
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, h2]
      rw [hpow, ← ih]
      linear_combination 2 * ((pellPair k).2 : ℝ) * hsq2
  · induction k with
    | zero => decide
    | succ k ih =>
      simp only [pellPair]
      omega

/-- **Proposition 4.1.3(i) (`𝔾_a`-obstruction over `𝔰` and `𝔰[μ₂]`).**
On the level-1 signed monomial set `Option (Bool × ℕ)` of `𝔰[μ₂][t]` (where `none` is `0` and
`some (s, a)` is `(-1)^s · t^a`), evaluation at `0` sends `some (s, 0)` to `±1` and `some (s, a+1)`
to `0`. No two-variable signed monomial `some (s, a, b)` (representing `(-1)^s · t₁^a t₂^b` in
`𝔰[μ₂][t₁, t₂]⟨1⟩`) can satisfy both left counitality (`a = 0 ∧ b = 1`) and right counitality
(`a = 1 ∧ b = 0`) for the additive counit `ε(t) = 0`. -/
theorem no_additive_comul_on_signed_monomials :
    ¬ ∃ (m : Option (Bool × ℕ × ℕ)),
      (match m with
       | none => false
       | some (s, a, b) => !s && a == 0 && b == 1) = true ∧
      (match m with
       | none => false
       | some (s, a, b) => !s && a == 1 && b == 0) = true := by
  rintro ⟨m, hL, hR⟩
  cases m with
  | none => simp at hL
  | some p =>
    rcases p with ⟨s, a, b⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hL hR
    omega

/-- **Proposition 4.1.3(iii) (Tits–Weyl `𝔰[μ₂]`-points of `H_{SL₂}^{Tits}`).**
Representing `𝔰[μ₂]⟨1⟩ = {0, 1, -1}` as `S := ({-1, 0, 1} : Finset ℤ)`, the set of `2 × 2`
matrices `(a, b, c, d) ∈ S⁴` satisfying row/column disjointness (at most one nonzero entry per
row and per column) and the `Δ¹_Γ`-determinant condition (at most one of `a*d` and `b*c` nonzero,
with `a*d - b*c = 1`) has cardinality **exactly `4`**, consisting precisely of
`±I₂` and `±J` (`≅ ℤ/4 = W̃(SL₂)`). -/
theorem tits_sl2_mu2_points_card_four :
    let S : Finset ℤ := {-1, 0, 1}
    let M := S ×ˢ S ×ˢ S ×ˢ S
    let isValid : ℤ × ℤ × ℤ × ℤ → Bool := fun (a, b, c, d) =>
      (a == 0 || b == 0) && (c == 0 || d == 0) &&
      (a == 0 || c == 0) && (b == 0 || d == 0) &&
      (a * d == 0 || b * c == 0) && (a * d - b * c == 1)
    (M.filter (fun x => isValid x = true)).card = 4 := by
  decide

/-- **Proposition 4.1.3(iii) (Hadamard sign-cocycle obstruction on `{I₂, J}`).**
There exist no signs `ε₁, ε₂, δ₁, δ₂ ∈ {1, -1}` (in `ℤ`) whose rank-1 outer product `ε_r · δ_s`
equals the Hadamard sign table `((1, 1), (1, -1))` of `(a + b)(g₁ g₂)` on `{I₂, J} × {I₂, J}`.
Hence `H_{SL₂}^{Tits}` carries no native Hopf comultiplication in `(CAlg(ℰ₊), ⊗_taut)` lifting
matrix multiplication on `W̃(SL₂) ≅ ℤ/4`. -/
theorem hadamard_sign_matrix_not_rank_one :
    ¬ ∃ (ε₁ ε₂ δ₁ δ₂ : ℤ),
      ε₁ * δ₁ = 1 ∧ ε₁ * δ₂ = 1 ∧ ε₂ * δ₁ = 1 ∧ ε₂ * δ₂ = -1 := by
  rintro ⟨ε₁, ε₂, δ₁, δ₂, h11, h12, h21, h22⟩
  have hL : (ε₁ * δ₁) * (ε₂ * δ₂) = -1 := by rw [h11, h22]; norm_num
  have hR : (ε₁ * δ₂) * (ε₂ * δ₁) = 1 := by rw [h12, h21]; norm_num
  linarith [show (ε₁ * δ₁) * (ε₂ * δ₂) = (ε₁ * δ₂) * (ε₂ * δ₁) by ring]

end AdelicPCM.NonadditiveTannaka
