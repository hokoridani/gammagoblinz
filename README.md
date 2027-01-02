# GammaGoblinz — Nonadditive Geometry & Lean 4 Formalization

Papers (LaTeX sources, illustrations, and compiled PDFs) and companion Lean 4 / Mathlib 4 formalization library by **Aata Hokoridani**.

Rendered papers webpage: [https://hokoridani.github.io/](https://hokoridani.github.io/)

## Papers (`papers/`)

| Paper | PDF | LaTeX source | Preprint / Notes |
|---|---|---|---|
| **Nonadditive Tannaka Duality: Enriched Reconstruction, Rigidity Collapse, and Unitarity** (30 pp., Jan 2027) | [`nonadditive-tannaka-duality.pdf`](./papers/nonadditive-tannaka-duality/nonadditive-tannaka-duality.pdf) | [`nonadditive-tannaka-duality.tex`](./papers/nonadditive-tannaka-duality/nonadditive-tannaka-duality.tex) | 5 figures; 31 Lean 4 theorems (`AdelicPCM`) |
| **Nonadditive Motives: The Universal Interval, Projective Bundles, and Archimedean Realizations** (28 pp., Jan 2027) | [`condensed-arithmetic-motives.pdf`](./papers/condensed-arithmetic-motives/condensed-arithmetic-motives.pdf) | [`condensed-arithmetic-motives.tex`](./papers/condensed-arithmetic-motives/condensed-arithmetic-motives.tex) | Self-contained TikZ figures; 11 Lean 4 theorems (`AdelicPCM`) |
| **Archimedean Liquid Untilting and Absolute Shtukas over $\mathbb{F}_1$** (28 pp., Dec 2026) | [`archimedean-untilting-absolute-shtukas.pdf`](./papers/archimedean-untilting-absolute-shtukas/archimedean-untilting-absolute-shtukas.pdf) | [`archimedean-untilting-absolute-shtukas.tex`](./papers/archimedean-untilting-absolute-shtukas/archimedean-untilting-absolute-shtukas.tex) | 6 figures; 24 Lean 4 theorems (`AdelicPCM`) |
| **Condensed Partially Additive Geometry: Compactified Arithmetic Curves and the Local Bridge to Weil's Explicit Formula** (44 pp., Dec 2026) | [`condensed-arithmetic-curve-unified.pdf`](./papers/condensed-arithmetic-curve-unified/condensed-arithmetic-curve-unified.pdf) | [`condensed-arithmetic-curve-unified.tex`](./papers/condensed-arithmetic-curve-unified/condensed-arithmetic-curve-unified.tex) | [hexagon:2612.12431v1](https://hexagonmath.org/2612.12431v1); 7 figures; 104 Lean 4 theorems (`AdelicPCM`) |
| **Liquid Archimedean $\Gamma$-Rings: Residue Retracts, Non-Euclidean Modules, and Spherical $K$-Theory** (35 pp., Dec 2026) | [`liquid-gamma-modules-ktheory.pdf`](./papers/liquid-gamma-modules-ktheory/liquid-gamma-modules-ktheory.pdf) | [`liquid-gamma-modules-ktheory.tex`](./papers/liquid-gamma-modules-ktheory/liquid-gamma-modules-ktheory.tex) | [hexagon:2612.11380v1](https://hexagonmath.org/2612.11380v1); 4 figures; 33 Lean 4 theorems |

Each paper directory under `papers/` is self-contained and compiles cleanly with `pdflatex` (0 warnings, 0 overfull/underfull boxes).

## Lean 4 Verification Status

- **Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib 4 `v4.36.0`)
- **Targets:** `LiquidGammaModules` (standalone top-level copy) and `AdelicPCM` (full 16-module library)
- **Axiom & sorry audit:** **0 `sorry`s**, standard Lean/Mathlib axioms only

```bash
lake exe cache get
lake build
```

## Lean 4 Module Overview (`AdelicPCM/`)

| Module | Contents |
|---|---|
| [`AdelicPCM/LayerOne.lean`](./AdelicPCM/LayerOne.lean) | Partially additive sets ($\Gamma$-sets with injective Segal maps), monoidal unit $\mathfrak{s}$, and local $\Gamma$-rings $h\mathcal{O}_{K,\mathfrak{p}}$, $hB_1^{K_v}$ |
| [`AdelicPCM/BerkovichIntersection.lean`](./AdelicPCM/BerkovichIntersection.lean) | Berkovich tree metrics, local intersection multiplicities, and arithmetic pairing identities |
| [`AdelicPCM/CondensedTolerance.lean`](./AdelicPCM/CondensedTolerance.lean) | Condensed tolerance cohomology, persistent tolerance modules, and Banaszczyk/Pontryagin duality |
| [`AdelicPCM/LiquidScaling.lean`](./AdelicPCM/LiquidScaling.lean) | Liquid $r$-ball $\Gamma$-rings $hB_{1,r}^{K_v}$ ($0 < r \le 1$) and radial scaling filtrations |
| [`AdelicPCM/LiquidBoundaryFrobenius.lean`](./AdelicPCM/LiquidBoundaryFrobenius.lean) | Unit-sphere additive splitting ($r < 1$) and $\mathbb{R}_{>0}$-Frobenius action in the $r \searrow 0$ limit |
| [`AdelicPCM/MathlibCondensedAdeles.lean`](./AdelicPCM/MathlibCondensedAdeles.lean) | Condensed integral adeles $h\mathcal{O}_{\mathbb{A}_K} \subset h\mathbb{A}_K$, Picard group $\widehat{\operatorname{Pic}}(\operatorname{Spec}\mathcal{O}_K)$, and global sections $\mathfrak{s}[\mu_K]$ |
| [`AdelicPCM/HomotopyInterfaces.lean`](./AdelicPCM/HomotopyInterfaces.lean) | Homotopy/derived comparison interfaces and interleaved Serre spectral sequence bounds |
| [`AdelicPCM/WeilArchimedeanBridge.lean`](./AdelicPCM/WeilArchimedeanBridge.lean) | Local tolerance volume ratio ($\operatorname{Tor}_1$ at finite places, Jordan angles at archimedean places) and Weil explicit-formula distributions |
| [`AdelicPCM/WeilCohomologyDirichlet.lean`](./AdelicPCM/WeilCohomologyDirichlet.lean) | Connes–Meyer scaling cohomology $H^1_{\mathrm{scal}}(\mathcal{X}_K^{\mathrm{cond}})$ and Dirichlet series identities |
| [`AdelicPCM/WeilToeplitzGeometry.lean`](./AdelicPCM/WeilToeplitzGeometry.lean) | Toeplitz positivity, Weil quadratic form, and Hodge-index reductions |
| [`AdelicPCM/ArchimedeanShtukas.lean`](./AdelicPCM/ArchimedeanShtukas.lean) | Archimedean liquid untilting, diamond/tilt transitions, and absolute shtuka modifications |
| [`AdelicPCM/ArchimedeanLanglands.lean`](./AdelicPCM/ArchimedeanLanglands.lean) | Archimedean Weil group representations and local Langlands matching |
| [`AdelicPCM/TwistorHecke.lean`](./AdelicPCM/TwistorHecke.lean) | Twistor $\mathbb{P}^1$ line bundles, Hecke modifications, and real-structure slopes |
| [`AdelicPCM/LiquidGammaModules.lean`](./AdelicPCM/LiquidGammaModules.lean) | 33 theorems on liquid archimedean $\Gamma$-rings, residue retracts, non-Euclidean modules, and spherical $K$-theory (also mirrored at top-level [`LiquidGammaModules.lean`](./LiquidGammaModules.lean)) |
| [`AdelicPCM/NonadditiveTannaka.lean`](./AdelicPCM/NonadditiveTannaka.lean) | 31 theorems/equivalences on level-blindness ($F_2$), rigidity collapse, $\frac{1}{n}$-scaled vs. raw $\Gamma$-tensor duality, $\mathbb{G}_a$/Tits--Weyl/Hadamard obstructions, orbit-summability and tautness repair, Clifford monoids, automatic archimedean unitarity, isogenous separation, $hB_1^{\mathbb{C}}$-ball descent, and the Bohr Pell-sequence obstruction |
| [`AdelicPCM/NonadditiveMotives.lean`](./AdelicPCM/NonadditiveMotives.lean) | 11 theorems/equivalences on $\Delta^n_\Gamma$ base change and $r = 1$ phase transition, three-point Smirnov maps and complex minimax $\tau = 2$ at $e^{\pm i\pi/3}$, $C_2$-Brauer cohomology, and $h\mathbb{Z} \otimes_{\mathfrak{s}} h\mathbb{Z} \cong h\mathbb{Z}$ |
