# GammaGoblinz — Condensed Partially Additive Geometry (Lean 4 Formalization)

Companion Lean 4 / Mathlib 4 formalization library for:

1. **Aata Hokoridani**, *Liquid Archimedean $\Gamma$-Rings: Residue Retracts, Non-Euclidean Modules, and Spherical $K$-Theory* ([hexagon:2612.11380v1](https://hexagonmath.org/2612.11380v1), December 2026).
2. **Aata Hokoridani**, *Condensed Partially Additive Geometry: Compactified Arithmetic Curves and the Local Bridge to Weil's Explicit Formula* ([hexagon:2612.12431v1](https://hexagonmath.org/2612.12431v1), December 2026).
3. **Aata Hokoridani**, *Archimedean Liquid Untilting and Absolute Shtukas over $\mathbb{F}_1$* ([hokoridani.github.io](https://hokoridani.github.io/papers/archimedean-untilting-absolute-shtukas.pdf), December 2026).

All papers are also archived at [https://hokoridani.github.io/](https://hokoridani.github.io/).

## Verification Status

- **Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib 4 `v4.36.0`)
- **Targets:** `LiquidGammaModules` (standalone top-level copy) and `AdelicPCM` (full 14-module library)
- **Axiom & sorry audit:** **0 `sorry`s**, standard Lean/Mathlib axioms only

## Build & Verify Locally

```bash
lake exe cache get
lake build
```

## Module Overview

### `AdelicPCM/` — Condensed Arithmetic Curve, Weil Bridge, & Absolute Shtukas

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
