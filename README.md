# GammaGoblinz — Liquid Archimedean $\Gamma$-Rings (Lean 4 Formalization)

Companion Lean 4 / Mathlib 4 formalization for:

> **Aata Hokoridani**, *Liquid Archimedean $\Gamma$-Rings: Residue Retracts, Non-Euclidean Modules, and Spherical $K$-Theory* (December 28, 2026).

## Verification Status

- **File:** [`LiquidGammaModules.lean`](./LiquidGammaModules.lean)
- **Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib 4 `v4.36.0`)
- **Dependencies:** Four standard Mathlib imports only (`Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Analysis.MeanInequalities`, `Mathlib.Analysis.Complex.Norm`, `Mathlib.Data.Finset.Basic`)
- **Theorems:** **33 machine-checked theorems**, **0 `sorry`s**, **0 custom axioms**

## Build & Verify Locally

```bash
lake exe cache get
lake build
```

## Formalized Results Ledger

| Paper statement | Lean 4 theorem (`LiquidGammaModules.lean`) | Verified scope |
|---|---|---|
| Lemma 2.2.1(i) | `rpow_add_lt_of_pos` | Strict $(a+b)^r < a^r + b^r$ ($r < 1$) |
| Lemma 2.2.1(ii) | `complex_rpow_norm_add_eq_iff` | Equality iff $x = 0 \vee y = 0$ on $\mathbb{C}$ |
| Lemma 2.2.1(iii) | `arch_residue_ideal_sum_lt_one` | Closure of $\mathfrak{m}_{v,r}$ under summable tuples |
| Theorem 2.2.2(iii) | `arch_residue_fails_at_one` | $(\tfrac12, \tfrac12) \mapsto 1$ obstruction at $r = 1$ |
| Theorem 3.2.1(i) ($\Leftarrow$) | `lp_ball_admissible_r_le_p_le_one` | $r$-triangle inequality ($0 < r \le p \le 1$) |
| Theorem 3.2.1(i) ($\Leftarrow$) | `lp_ball_admissible_ge_one` | $r$-triangle inequality ($0 < r \le 1 \le p$) |
| Theorem 3.2.1(i) ($\Rightarrow$) | `lp_ball_fails_below_r` | Counterexample $2^{-1/r}(e_1, e_2)$ ($p < r$) |
| Theorem 3.3.1(i) | `disjoint_support_of_lr_isometry` | Disjoint supports for $0 < r < 1$ |
| Theorem 3.3.1(i) | `complex_r1_parallelogram_disjoint` | Parallelogram disjointness on $\mathbb{C}$ ($r = 1$) |
| Theorem 3.3.1(i) | `disjoint_support_of_l1_isometry` | Disjoint supports on $\mathbb{C}^n$ ($r = 1$) |
| Theorem 3.2.1(iii) | `l2_le_lr_norm` | Lower bound $\|x\|_2 \le \|x\|_r$ ($0 < r \le 1$) |
| Theorem 3.2.1(iii) | `lr_le_distortion_l2` | Hölder bound $\|x\|_r \le n^{1/r - 1/2}\|x\|_2$ |
| Theorem 3.2.1(iii) | `distortion_all_ones_exact` | Exactness of $n^{1/r - 1/2}$ on $(1,\dots,1)$ |
| Theorem 4.3.1(i) | `r1_halving_double_summable` | Halving diagonal $\Delta_{1/2}$ at $r = 1$ |
| Theorem 4.3.1(ii) | `open_ball_wedge_dichotomy` | Exact wedge $B_{1,r} = \mathfrak{s}[S] \vee \mathfrak{m}_{v,r}$ |
| Theorem 4.3.1(ii) | `open_ball_eps_split` | $\varepsilon$-peeling $(\varepsilon R)^r + ((1-\varepsilon)R)^r \le 1$ |
| Theorem 4.3.1(ii) | `small_ball_additive_closure` | Additivity on small ball $B_{2^{-1/r}}$ |
| Theorem 4.3.3(i) | `strict_open_ball_mul_closed` | Multiplicative closure of $\mathfrak{m}_{v,r}^{< 1}$ |
| Theorem 4.3.3(ii) | `sphere_boundary_drop_or_merge_strict` | Strict $r$-sum drop on $S_r^{(k)}$ |
| Theorem 4.3.3(iii) | `free_two_tuple_exists` | Free pair $(2^{-1/r}, -2^{-1/r}) \in S_r^{(2),\mathrm{free}}$ |
| Theorem 5.1.1(i) | `radial_unit_mul_eq_one_iff` | $t_1 t_2 = 1 \iff t_1 = t_2 = 1$ on $(0, 1]$ |
| Theorem 5.1.1(iv) | `radial_frob_sum` | Degree scaling $\sum \alpha u_i = \alpha \sum u_i$ |
| Lemma 5.3.2(ii) | `pushout_sInf_isometry` | Exact `sInf` isometry $A' \hookrightarrow B \sqcup_A A'$ |
| Lemma 5.3.2(ii) | `pushout_sInf_triangle` | Exact `sInf` $r$-triangle inequality |
| Lemma 5.3.2(i) | `rquasinorm_le_max_basis_lr` | Basis $\ell^r$ upper bound for $r$-quasinorms |
| Theorem 5.3.3(i) | `rquasinorm_directed_common_lower` | Pointwise directedness $C^{-1} n_1 \le \min(n_1, n_2)$ |
| Theorem 5.3.3(ii) | `skew_quotient_sInf_eq` | Exact skew quotient $\inf(|x+t|^r + |y+\theta t|^r)$ |
| Theorem 6.2.2 | `lp_diag_quotient_sInf_eq_ge_one` | Diagonal $\ell^p$ quotient $\inf(|t|^p + |1+t|^p) = 2^{1-p}$ |
| Theorem 6.2.2 | `linf_diag_quotient_sInf_eq` | Diagonal $\ell^\infty$ quotient $\inf\max(|t|, |1+t|) = \tfrac12$ |
| Theorem 6.2.2 | `arakelov_defect_eq_one_iff_two` | Multiplicative defect $d_p = 1 \iff p = 2$ |
| Theorem 6.4.1(i) | `p2_pushout_fails_isometry` | Hilbert quotient $\inf(|a|^2 + |c-a|^2) = \tfrac12 |c|^2$ |

Plus two helper lemmas (`rpow_add_le_of_nonneg` and `pow_sum_ge_two_rpow`), totaling **33 theorems**.
