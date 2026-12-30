# Parrilo–Robertson–Saracino Bounds for Monochromatic 3-APs (Erdős Problem 1186)

A self-contained, axiom-clean Lean 4 formalization of the asymptotic bounds of Parrilo, Robertson, and Saracino (2008) on the minimum density $\delta_3$ of monochromatic 3-term arithmetic progressions in 2-colorings of $\{1, \dots, n\}$:

$$\frac{1675}{32768} \le \delta_3 \le \frac{117}{2192}.$$

## 1. Overview & Motivation

In `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/1186.lean` defines `monoCount k n c`, `minMonoCount k n`, and $\delta_k = \liminf_{n \to \infty} A(n; k) / n^2$, and states `Erdos1186.erdos_1186.variants.prs_bounds` establishing both the lower bound $1675/32768 \approx 0.05112$ and the upper bound $117/2192 \approx 0.05338$ originally proved by Parrilo, Robertson, and Saracino [PRS08].

## 2. Formalized Theorem & Upstream Alignment

| Theorem | Upstream Statement (`1186.lean`) | Alignment | Axioms |
| --- | --- | --- | --- |
| `Erdos1186.erdos_1186.variants.prs_bounds` | `1675 / 32768 ≤ δ 3 ∧ δ 3 ≤ 117 / 2192` | `EXACT` | `propext`, `Classical.choice`, `Quot.sound` |

All definitions (`monoCount`, `minMonoCount`, `δ`) in `Solution.lean` match `Challenge.lean` and the upstream `formal-conjectures` statement verbatim.

## 3. Proof Strategy

### Lower Bound (`1675 / 32768 ≤ δ 3`)
1. **Spin identity**: For any 2-coloring $c : \mathbb{N} \to \mathrm{Bool}$ with $\sigma(x) \in \{-1, +1\}$, monochromatic 3-APs correspond to pairs $(x, z)$ with $x < z$ and $x \equiv z \pmod 2$, weighted by $\frac{1}{4}(1 + \sigma_x \sigma_z + \sigma_x \sigma_m + \sigma_m \sigma_z)$ where $m = (x+z)/2$.
2. **128-block discretization**: Partition $[1, 128q]$ ($q$ even) into 128 contiguous blocks of length $q$ and define averaged block spins $x_u \in [-1, 1]$.
3. **Centro-symmetric PSD certificate** (`Solution/CertPlus.lean`, `Solution/CertMinus.lean`, `Solution/PSD.lean`): Using the exact 128-entry dual vector $d_4$ ($\sum d_4 = 5456 = 4 \cdot 1364$) from [PRS08], split the $128 \times 128$ symmetric matrix into two $64 \times 64$ blocks $M_+$ and $M_-$, each verified positive semidefinite via diagonally dominant integer Cholesky certificates checked purely inside the Lean kernel (`decide +kernel`, zero `native_decide`).
4. **Exact boundary mismatch count** (`Solution/LowerBound.lean`): Show the boundary disagreement between the continuous indicator `bInd` and the block indicator `bVal` across all $128 \times 128$ blocks is bounded by exactly $64 q^2$, yielding $(1/2 - 1/128 - 1364/16384)/8 = 6700/131072 = 1675/32768$.

### Upper Bound (`δ 3 ≤ 117 / 2192`)
1. **Explicit 12-segment coloring** (`Solution/UpperBound.lean`): Construct the periodic/scaled 12-segment coloring of $[1, n]$ with period weight $W = 548$.
2. **Exact strip-area counting**: Bound each monochromatic segment triple $(s_1, s_2, s_3)$ by the exact doubled lattice strip area `stripArea2`, summing to $128232$ and yielding $\frac{128232}{8 \cdot 548^2} = \frac{117}{2192}$ up to an $O(n)$ error term.

## 4. Repository Structure

- `Challenge.lean` — Verbatim theorem statement and definitions from `google-deepmind/formal-conjectures`.
- `Solution.lean` — Final proof combining upper and lower bounds via `Filter.liminf`.
- `Solution/CertPlus.lean` — Kernel-verified Cholesky certificate for the even/symmetric $64 \times 64$ block $M_+$.
- `Solution/CertMinus.lean` — Kernel-verified Cholesky certificate for the odd/antisymmetric $64 \times 64$ block $M_-$.
- `Solution/PSD.lean` — General diagonal-dominance PSD lemma and proof of `prs_quad_lower_bound`.
- `Solution/LowerBound.lean` — Block discretization, exact boundary mismatch bound, and `monoCount_lower_even`.
- `Solution/UpperBound.lean` — 12-segment coloring construction, `stripArea2` bounds, and `monoCount_cUB_le`.
- `comparator.json` — Palomar comparator configuration (`definition_names: []`).
- `formalization.yaml` — Machine-readable metadata (schema v0.4).

## 5. Toolchain & Dependencies

- **Lean**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 6. Build & Verification

```bash
lake build Challenge Solution
```

Verify axioms directly:

```bash
lake env lean --stdin <<< 'import Solution
#print axioms Erdos1186.erdos_1186.variants.prs_bounds'
```

Expected output:

```text
'Erdos1186.erdos_1186.variants.prs_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Axiom & Soundness Audit

- Zero `sorry`
- Zero `admit`
- Zero `native_decide`
- Zero custom axioms
- Verified axioms: `[propext, Classical.choice, Quot.sound]`
- Pure Lean kernel verification of both integer Cholesky certificates via `decide +kernel`.

## 8. Palomar Verification

This repository includes `.github/workflows/palomar-preflight.yml` pinned to `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` with `comparator.json` specifying the exact theorem target `Erdos1186.erdos_1186.variants.prs_bounds` and `definition_names: []`.

## 9. References

1. Pablo A. Parrilo, Aaron Robertson, and Dan Saracino, *On the asymptotic minimum number of monochromatic 3-term arithmetic progressions*, J. Combin. Theory Ser. A 115 (2008), 185–192. [arXiv:math/0609532](https://arxiv.org/abs/math/0609532)
2. `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/1186.lean`.

## 10. License

Licensed under the [Apache License, Version 2.0](LICENSE).

## 11. Attribution & AI Disclosure

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)
- Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.
