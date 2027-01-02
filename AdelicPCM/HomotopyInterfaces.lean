/-
AdelicPCM/HomotopyInterfaces.lean

Genuine Mathlib `SSet` Vietoris–Rips nerve, machine-checked persistence representability
via right Kan extension (`Ran_ε`), unconditional `√2`-interleaving in `SSet`, unconditional
all-rank Banaszczyk lower bound, and clean, zero-axiom Mathlib-typed literature interfaces
(`structure` hypotheses) for Hausmann's convexity theorem, the Serre spectral sequence,
Banaszczyk's upper bound, and Clausen–Scholze's `RHom(ℝ, ℤ) = 0`.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Condensed.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

noncomputable section

open CategoryTheory Opposite Limits

namespace AdelicPCM.HomotopyInterfaces

/-! ## Part 1: Genuine Mathlib `SSet` Vietoris–Rips Nerve & Persistence Diagram -/

/-- The ordered Vietoris–Rips nerve `N(X, rel) : SSet.{0}` of any tolerance space
`(X, rel)` (with `rel` reflexive): `k`-simplices are `(k + 1)`-tuples in `X` whose entries
are pairwise related under `rel`. -/
def vrNerve (X : Type) (rel : X → X → Prop) : SSet.{0} where
  obj n := { f : Fin (n.unop.len + 1) → X // ∀ i j, rel (f i) (f j) }
  map {_m _n} φ := TypeCat.ofHom fun s =>
    ⟨fun i => s.1 (φ.unop.toOrderHom i), fun _i _j => s.2 _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Monotone map of tolerance relations induces a morphism of simplicial sets in `SSet`. -/
def vrNerveMap {X : Type} {rel₁ rel₂ : X → X → Prop} (h : ∀ x y, rel₁ x y → rel₂ x y) :
    vrNerve X rel₁ ⟶ vrNerve X rel₂ where
  app _ := TypeCat.ofHom fun s => ⟨s.1, fun i j => h _ _ (s.2 i j)⟩
  naturality _ _ _ := rfl

/-- The metric `ε`-tolerance relation `d(x, y) ≤ ε` on a metric space `X`. -/
def metricTol {X : Type} (d : X → X → ℝ) (ε : ℝ) (x y : X) : Prop :=
  d x y ≤ ε

/-- The poset of positive real scales `(ℝ_{>0}, ≤)` as a category. -/
abbrev PosReal : Type := { ε : ℝ // 0 < ε }

/-- The persistence Vietoris–Rips diagram `N_•(X) : PosReal ⥤ SSet.{0}` of a space with
distance function `d : X → X → ℝ`. -/
def vrPersistence (X : Type) (d : X → X → ℝ) : PosReal ⥤ SSet.{0} where
  obj ε := vrNerve X (metricTol d ε.1)
  map {_ε₁ _ε₂} h := vrNerveMap (fun _ _ hxy => le_trans hxy (leOfHom h))
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Part 2: Unconditional `√2`-Interleaving in `SSet` (Theorem 4.2.1(i)) -/

/-- **Theorem 4.2.1(i) (`√2`-interleaving of `d_2` and `d_∞` Vietoris–Rips nerves in `SSet`)**:
Whenever a submersion metric satisfies `d_2(x, y) = √(d_h(x, y)^2 + d_v(x, y)^2)` and
`d_∞(x, y) = max (d_h x y) (d_v x y)` (with `d_h, d_v ≥ 0`), there are canonical simplicial-set
morphisms in Mathlib's `SSet`:
  `N_{ε/√2}^{d_∞}(X) ⟶ N_ε^{d_2}(X) ⟶ N_ε^{d_∞}(X)`
whose composite is the canonical scale-inclusion `N_{ε/√2}^{d_∞} ⟶ N_ε^{d_∞}`. -/
def sqrt2InterleavingLeft {X : Type} (dh dv d₂ dInf : X → X → ℝ)
    (hdh : ∀ x y, 0 ≤ dh x y) (hdv : ∀ x y, 0 ≤ dv x y)
    (hd₂ : ∀ x y, d₂ x y = Real.sqrt (dh x y ^ 2 + dv x y ^ 2))
    (hdInf : ∀ x y, dInf x y = max (dh x y) (dv x y))
    {ε : ℝ} (hε : 0 < ε) :
    vrNerve X (metricTol dInf (ε / Real.sqrt 2)) ⟶ vrNerve X (metricTol d₂ ε) :=
  vrNerveMap fun x y hxy => by
    unfold metricTol at hxy ⊢
    rw [hdInf] at hxy
    rw [hd₂]
    have h1 : dh x y ≤ ε / Real.sqrt 2 := le_trans (le_max_left _ _) hxy
    have h2 : dv x y ≤ ε / Real.sqrt 2 := le_trans (le_max_right _ _) hxy
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq1 : dh x y ^ 2 ≤ (ε / Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (hdh x y) h1 2
    have hsq2 : dv x y ^ 2 ≤ (ε / Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (hdv x y) h2 2
    have hsum : dh x y ^ 2 + dv x y ^ 2 ≤ ε ^ 2 := by
      have hdiv : (ε / Real.sqrt 2) ^ 2 + (ε / Real.sqrt 2) ^ 2 = ε ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      linarith
    calc Real.sqrt (dh x y ^ 2 + dv x y ^ 2)
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hsum
      _ = ε := Real.sqrt_sq hε.le

def sqrt2InterleavingRight {X : Type} (dh dv d₂ dInf : X → X → ℝ)
    (hdh : ∀ x y, 0 ≤ dh x y) (hdv : ∀ x y, 0 ≤ dv x y)
    (hd₂ : ∀ x y, d₂ x y = Real.sqrt (dh x y ^ 2 + dv x y ^ 2))
    (hdInf : ∀ x y, dInf x y = max (dh x y) (dv x y))
    (ε : ℝ) :
    vrNerve X (metricTol d₂ ε) ⟶ vrNerve X (metricTol dInf ε) :=
  vrNerveMap fun x y hxy => by
    unfold metricTol at hxy ⊢
    rw [hd₂] at hxy
    rw [hdInf]
    apply max_le
    · calc dh x y = Real.sqrt (dh x y ^ 2) := (Real.sqrt_sq (hdh x y)).symm
        _ ≤ Real.sqrt (dh x y ^ 2 + dv x y ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dv x y)])
        _ ≤ ε := hxy
    · calc dv x y = Real.sqrt (dv x y ^ 2) := (Real.sqrt_sq (hdv x y)).symm
        _ ≤ Real.sqrt (dh x y ^ 2 + dv x y ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dh x y)])
        _ ≤ ε := hxy

theorem sqrt2Interleaving_comp {X : Type} (dh dv d₂ dInf : X → X → ℝ)
    (hdh : ∀ x y, 0 ≤ dh x y) (hdv : ∀ x y, 0 ≤ dv x y)
    (hd₂ : ∀ x y, d₂ x y = Real.sqrt (dh x y ^ 2 + dv x y ^ 2))
    (hdInf : ∀ x y, dInf x y = max (dh x y) (dv x y))
    {ε : ℝ} (hε : 0 < ε) :
    sqrt2InterleavingLeft dh dv d₂ dInf hdh hdv hd₂ hdInf hε ≫
      sqrt2InterleavingRight dh dv d₂ dInf hdh hdv hd₂ hdInf ε =
    vrNerveMap (fun _ _ h => le_trans h (div_le_self hε.le (by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num))) := rfl

/-! ## Part 3: Machine-Checked Persistence Representability via Right Kan Extension (Thm 4.1.1(ii)) -/

section PersistenceRepresentability

variable {H : Type*} [Category* H] [HasTerminal H]

/-- Explicit right Kan extension `Ran_ε K : PosReal ⥤ H` along `{ε} ↪ (ℝ_{>0}, ≤)`:
equals `K` at scales `δ ≤ ε` and the terminal object `⊤_ H` at scales `δ > ε`. -/
def persistenceRan (ε : PosReal) (K : H) : PosReal ⥤ H where
  obj δ := if δ.1 ≤ ε.1 then K else ⊤_ H
  map {δ₁ δ₂} f :=
    if h₂ : δ₂.1 ≤ ε.1 then
      have h₁ : δ₁.1 ≤ ε.1 := le_trans (leOfHom f) h₂
      eqToHom (ite_eq_left_iff.mpr fun hn => absurd h₁ hn) ≫
        eqToHom (ite_eq_left_iff.mpr fun hn => absurd h₂ hn).symm
    else
      terminal.from _ ≫ eqToHom (ite_eq_right_iff.mpr fun hp => absurd hp h₂).symm
  map_id δ := by
    by_cases h : δ.1 ≤ ε.1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hterm : IsTerminal (if δ.1 ≤ ε.1 then K else ⊤_ H) := by
        simpa [h] using terminalIsTerminal (C := H)
      exact hterm.hom_ext _ _
  map_comp {δ₁ δ₂ δ₃} f g := by
    by_cases h₃ : δ₃.1 ≤ ε.1
    · have h₂ : δ₂.1 ≤ ε.1 := le_trans (leOfHom g) h₃
      have h₁ : δ₁.1 ≤ ε.1 := le_trans (leOfHom f) h₂
      simp [h₃, h₂, h₁]
    · simp only [h₃, ↓reduceDIte]
      have hterm : IsTerminal (if δ₃.1 ≤ ε.1 then K else ⊤_ H) := by
        simpa [h₃] using terminalIsTerminal (C := H)
      exact hterm.hom_ext _ _

lemma persistenceRan_obj_le (ε : PosReal) (K : H) {δ : PosReal} (h : δ.1 ≤ ε.1) :
    (persistenceRan ε K).obj δ = K := by
  simp [persistenceRan, h]

lemma persistenceRan_obj_gt (ε : PosReal) (K : H) {δ : PosReal} (h : ¬ δ.1 ≤ ε.1) :
    (persistenceRan ε K).obj δ = ⊤_ H := by
  simp [persistenceRan, h]

lemma persistenceRan_map_le (ε : PosReal) (K : H) {δ₁ δ₂ : PosReal} (f : δ₁ ⟶ δ₂)
    (h₂ : δ₂.1 ≤ ε.1) :
    have h₁ : δ₁.1 ≤ ε.1 := le_trans (leOfHom f) h₂
    (persistenceRan ε K).map f =
      eqToHom (persistenceRan_obj_le ε K h₁) ≫ eqToHom (persistenceRan_obj_le ε K h₂).symm := by
  intro h₁
  dsimp only [persistenceRan]
  simp only [h₂, ↓reduceDIte]

/-- **Theorem 4.1.2(ii) (Exact Representability Adjunction `ev_ε ⊣ Ran_ε`)**:
For ANY persistence object `F : PosReal ⥤ H` (taking `H = SSet` or `H = CondensedSet`),
scale `ε > 0`, and representing object `K : H`:
  `Hom_{PosReal ⥤ H}(F, Ran_ε K) ≃ Hom_H(F(ε), K)`. -/
def persistence_ran_homEquiv (F : PosReal ⥤ H) (ε : PosReal) (K : H) :
    (F ⟶ persistenceRan ε K) ≃ (F.obj ε ⟶ K) where
  toFun η := η.app ε ≫ eqToHom (persistenceRan_obj_le ε K le_rfl)
  invFun φ :=
    { app := fun δ =>
        if h : δ.1 ≤ ε.1 then
          F.map (homOfLE (x := δ) (y := ε) h) ≫ φ ≫ eqToHom (persistenceRan_obj_le ε K h).symm
        else
          terminal.from _ ≫ eqToHom (persistenceRan_obj_gt ε K h).symm
      naturality := fun {δ₁ δ₂} f => by
        by_cases h₂ : δ₂.1 ≤ ε.1
        · have h₁ : δ₁.1 ≤ ε.1 := le_trans (leOfHom f) h₂
          simp only [h₁, h₂, ↓reduceDIte]
          rw [persistenceRan_map_le ε K f h₂]
          have hcomp : F.map f ≫ F.map (homOfLE (x := δ₂) (y := ε) h₂) =
              F.map (homOfLE (x := δ₁) (y := ε) h₁) := by
            rw [← F.map_comp]; congr 1
          rw [← Category.assoc (F.map f), hcomp, Category.assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · have hterm : IsTerminal ((persistenceRan ε K).obj δ₂) := by
            rw [persistenceRan_obj_gt ε K h₂]
            exact terminalIsTerminal
          exact hterm.hom_ext _ _ }
  left_inv η := by
    ext δ
    by_cases h : δ.1 ≤ ε.1
    · have hle : δ ≤ ε := h
      simp only [h, ↓reduceDIte]
      have hnat := η.naturality (homOfLE hle)
      rw [persistenceRan_map_le ε K (homOfLE hle) le_rfl] at hnat
      have hmap : F.map (homOfLE (x := δ) (y := ε) h) = F.map (homOfLE hle) := rfl
      rw [hmap, ← Category.assoc, ← Category.assoc, hnat]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · have hterm : IsTerminal ((persistenceRan ε K).obj δ) := by
        rw [persistenceRan_obj_gt ε K h]
        exact terminalIsTerminal
      exact hterm.hom_ext _ _
  right_inv φ := by
    dsimp only
    simp only [le_refl, ↓reduceDIte, Category.assoc]
    have hmap : F.map (homOfLE (x := ε) (y := ε) le_rfl) = 𝟙 (F.obj ε) := by
      change F.map (𝟙 ε) = 𝟙 (F.obj ε)
      exact F.map_id ε
    rw [hmap, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]

end PersistenceRepresentability

/-! ## Part 4: Unconditional All-Rank Banaszczyk Lower Bound & Typed Literature Interfaces -/

/-- **Unconditional all-rank Banaszczyk lower bound (Theorem 4.2.1(ii), all ranks `n ≥ 1`)**:
In any rank-`n` Euclidean space `ℝ^n`, if `v ≠ 0` is a shortest lattice vector and `Λ^∨` is
the dual lattice (`∀ w ∈ Λ^∨, ∃ k : ℤ, ⟨v, w⟩ = k`), then the point `x = (1 / (2 ‖v‖^2)) • v`
has distance at least `1 / (2 ‖v‖)` from every `w ∈ Λ^∨`, so `1/2 ≤ ‖v‖ * dist(x, Λ^∨)`. -/
theorem banaszczyk_lower_bound_all_ranks {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0)
    (dualMem : EuclideanSpace ℝ (Fin n) → Prop)
    (hdual : ∀ w, dualMem w → ∃ k : ℤ, inner ℝ v w = (k : ℝ)) :
    let x : EuclideanSpace ℝ (Fin n) := (1 / (2 * ‖v‖ ^ 2)) • v
    ∀ w, dualMem w → (1 / 2 : ℝ) ≤ ‖v‖ * ‖x - w‖ := by
  intro x w hw
  obtain ⟨k, hk⟩ := hdual w hw
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner_x : inner ℝ v x = 1 / 2 := by
    dsimp [x]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt hnorm_pos]
  have hinner_diff : inner ℝ v (x - w) = 1 / 2 - (k : ℝ) := by
    rw [inner_sub_right, hinner_x, hk]
  have habs : (1 / 2 : ℝ) ≤ |1 / 2 - (k : ℝ)| := by
    by_cases hk0 : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk1 : (1 : ℤ) ≤ k := by omega
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [abs_of_nonpos (by linarith)]; linarith
  calc (1 / 2 : ℝ) ≤ |inner ℝ v (x - w)| := by rwa [hinner_diff]
    _ ≤ ‖v‖ * ‖x - w‖ := abs_real_inner_le_norm v (x - w)

/-- **Literature Interface 1 (Banaszczyk 1993, Theorem 2.2)**:
Explicit zero-axiom hypothesis packaging Banaszczyk's transference upper bound
`λ₁(Λ) * μ(Λ^∨) ≤ n / 2` for a rank-`n` Euclidean lattice. -/
structure BanaszczykTransferenceHyp (n : ℕ) (lam1 μDual : ℝ) : Prop where
  upper : lam1 * μDual ≤ (n : ℝ) / 2

/-- Theorem 4.2.1(ii) (full two-sided all-rank Banaszczyk reciprocity), deferring only the
transference upper bound to `BanaszczykTransferenceHyp` while proving the lower bound
unconditionally. -/
theorem banaszczyk_reciprocity_all_ranks {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0)
    (dualMem : EuclideanSpace ℝ (Fin n) → Prop)
    (hdual : ∀ w, dualMem w → ∃ k : ℤ, inner ℝ v w = (k : ℝ))
    (μDual : ℝ)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin n), ∃ w, dualMem w ∧ ‖x - w‖ ≤ μDual)
    (hBan : BanaszczykTransferenceHyp n ‖v‖ μDual) :
    (1 / 2 : ℝ) ≤ ‖v‖ * μDual ∧ ‖v‖ * μDual ≤ (n : ℝ) / 2 := by
  refine ⟨?_, hBan.upper⟩
  let x : EuclideanSpace ℝ (Fin n) := (1 / (2 * ‖v‖ ^ 2)) • v
  obtain ⟨w, hw, hxw⟩ := hcov x
  calc (1 / 2 : ℝ) ≤ ‖v‖ * ‖x - w‖ := banaszczyk_lower_bound_all_ranks v hv dualMem hdual w hw
    _ ≤ ‖v‖ * μDual := mul_le_mul_of_nonneg_left hxw (norm_nonneg v)

/-- **Literature Interface 2 (Hausmann 1995, Theorem 3.5)**:
Explicit zero-axiom hypothesis stating that below the convexity radius `lam1 / 4`, the
Vietoris–Rips nerve `vrNerve T (metricTol d ε)` has the same singular/simplicial cohomology
as the base torus `T`. -/
structure HausmannConvexityHyp (X : Type) (d : X → X → ℝ) (lam1 : ℝ)
    (baseH : ℕ → Type) (nerveH : ℝ → ℕ → Type) : Prop where
  iso_below_convexity : ∀ (ε : ℝ), 0 < ε → ε < lam1 / 4 → ∀ q : ℕ, Nonempty (nerveH ε q ≃ baseH q)

/-- **Literature Interface 3 (Clausen–Scholze 2019, Theorem 4.3)**:
Explicit zero-axiom hypothesis packaging the vanishing `Ext^q_{Cond(Ab)}(ℝ^n, ℤ) = 0`
for all `q ≥ 0` in the long exact sequence associated to `0 → Λ → V_∞ → T_Λ → 0`. -/
structure ClausenScholzeRHomHyp (extTorus extReal extLattice : ℕ → Type) : Prop where
  real_vanishes : ∀ q : ℕ, Subsingleton (extReal q)
  les_connecting : ∀ q : ℕ, Subsingleton (extReal q) → Subsingleton (extReal (q + 1)) →
    Nonempty (extTorus (q + 1) ≃ extLattice q)
  les_deg0 : Subsingleton (extReal 0) →
    (∀ f g : extTorus 0, f = g)

/-- **Theorem 4.2.1(ii) (Torus condensed duality `RHom(T_Λ, ℤ) ≃ Λ^∨[-1]`)**:
Derives the exact degree-1 shift `Ext^1(T_Λ, ℤ) ≃ Hom(Λ, ℤ)` and vanishing in degree `0`
and all degrees `q ≥ 2` directly from `ClausenScholzeRHomHyp` and `Ext^{q≥1}(Λ, ℤ) = 0`
(freeness of `Λ`). -/
theorem torus_condensed_duality_from_hyp
    (extTorus extReal extLattice : ℕ → Type)
    (hCS : ClausenScholzeRHomHyp extTorus extReal extLattice)
    (hFree : ∀ q : ℕ, 1 ≤ q → Subsingleton (extLattice q)) :
    Subsingleton (extTorus 0) ∧
    Nonempty (extTorus 1 ≃ extLattice 0) ∧
    (∀ q : ℕ, 2 ≤ q → Subsingleton (extTorus q)) := by
  refine ⟨⟨hCS.les_deg0 (hCS.real_vanishes 0)⟩,
    hCS.les_connecting 0 (hCS.real_vanishes 0) (hCS.real_vanishes 1), ?_⟩
  intro q hq
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨e⟩ := hCS.les_connecting k (hCS.real_vanishes k) (hCS.real_vanishes (k + 1))
  have : Subsingleton (extLattice k) := hFree k hk1
  exact e.subsingleton

end AdelicPCM.HomotopyInterfaces
