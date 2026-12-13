# SumDiffUpperBound: Rational Upper Bounds on the Sum–Difference Exponent and `C_3a`

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C3aGHR.c3a_ghr_upper_bound`: exact rational upper bounds on the universal two-set sum–difference exponent $\lambda_*$ and the Gyarmati–Hennecart–Ruzsa constant $0 \le C_{3a} \le 4687684450769913/3593842235630380 < 1.304366$. All arguments rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Comparison with Prior Literature

The Gyarmati–Hennecart–Ruzsa sum–difference constant $C_{3a}$, tracked as constant `3a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/3a.html), is the supremum of exponents $t > 1$ such that there exist $K > 0$ and $c > 0$ such that for every $n_0 \in \mathbb{N}$ there exist finite sets $A, B \subset \mathbb{Z}$ with $|A| \ge n_0$ and $B \neq \emptyset$ satisfying $|A + B| \le K |A|$ and $|A - B| \ge c |A + B|^t$. Closely linked is the two-set sum–difference exponent $\lambda_* = \inf\{\lambda \in \mathbb{R} : \forall \text{ finite } X, Y \subset \mathbb{Z},\ |X - Y| \le |X + Y|^\lambda\}$.

- **Gyarmati, Hennecart, and Ruzsa (2007)** (`[GHR2007]`, [doi:10.7169/facm/1229618749](https://doi.org/10.7169/facm/1229618749)) introduced $C_{3a}$ and established $C_{3a} \le 4/3$.
- **Kleinwaks (2026)** (`[K2026c]`, [`PALOMAR-2026-09-30-000021 v1`](https://palomar-registry.org/entry?id=PALOMAR-2026-09-30-000021&version=1), [`kleinwaks/sum-difference`](https://github.com/kleinwaks/sum-difference)) proved $\lambda_* \le (9451 e - 3286)/(5378 e + 787) \approx 1.454277449$ and $C_{3a} \le (13524 e - 7359)/(9451 e - 3286) \approx 1.3123733021$ via non-Shannon information inequalities and the multiscale transfer $C_{3a} \le 2 - 1/\lambda_*$.
- **Lluís Eriksson (2026)** (`[Eri2026]`, *Exact Minimax Duality and Sharp World Records for the Two-Copy Matúš–Csirmaz Sum–Difference Hierarchy*, [AIRR.SCIENCE ARR-2026-4W1AYWVB5V8819ZB](https://airr.science/papers/ARR-2026-4W1AYWVB5V8819ZB); an asterisk `*` on `teorth/optimizationproblems` marks a candidate entry that has not yet met the table's full verification standard) reported $\lambda_\infty = (814e - 237)/(455e + 122) \approx 1.45397034$ and $C_{3a} \le (1173e - 596)/(814e - 237) \approx 1.3122280616^*$ via a two-copy Matúš–Csirmaz hierarchy.
- Known lower bounds reach approximately $1.21418$ (see `constants/3a.md`).

Adapting the entropic two-copy and multiscale Plünnecke–Ruzsa transfer framework of Kleinwaks (`[K2026c]`), this formalization certifies a shifted 2-Copy + $U$ non-Shannon cut system combining Matúš (2007), the five-variable family of E. P. Csirmaz and L. Csirmaz (2026, *Information Inequalities for Five Random Variables*, [arXiv:2512.23316v2](https://arxiv.org/abs/2512.23316v2), §9 eq. (31); extending four-variable book-inequality background in L. Csirmaz 2014, *IEEE Trans. Inform. Theory* 60(11), 6811–6818), and four-variable $\mathrm{DFZ}_7$ cuts over a finite $N = 30$ symmetrized convolution grid. Using constraints involving the auxiliary shifted variable $U$, the formalization certifies the following bounds (`C3aGHR.c3a_ghr_upper_bound`):

1. **All abelian groups** (for every `[AddCommGroup G]`, without a 2-torsion assumption, including $\mathbb{F}_2^n$):
   $$|X - Y| \le |X + Y|^{7194822468622638 / 4999999966830215} \qquad (\approx 1.4389645).$$
2. **2-torsion-free abelian groups** (in particular $G = \mathbb{Z}$):
   $$|X - Y| \le |X + Y|^{3593842235630380 / 2500000020490847} \qquad (\approx 1.4375369),$$
   yielding $1 \le \lambda_* \le 3593842235630380 / 2500000020490847$.
3. **Gyarmati–Hennecart–Ruzsa constant $C_{3a}$**:
   $$0 \le C_{3a} \le \frac{4687684450769913}{3593842235630380} \approx 1.304365674 < \frac{1304366}{1000000} < \frac{1312373}{1000000}.$$

## Proof Architecture

The Lean project contains 24 `.lean` source files (`Solution.lean` imports `SumDiffUpperBound.EntropyAndTransfer` and `SumDiffUpperBound.RationalCertificates`, never `Challenge.lean`) in five stages:

1. **Finite Shannon Entropy & Multiscale Transfer (`FinProbSpaces`, `Submodularity`, `ConditionalCopy`, `MultiscalePacking`, `EntropyAndTransfer`)**:
   Defines finite Shannon entropy, proves chain rule, submodularity, conditional copying, Plünnecke–Ruzsa localization, and the multiscale transfer `C3aGHR.transfer_upper_bound` ($|X - Y| \le |X + Y|^\lambda \implies C_{3a} \le 2 - 1/\lambda$).
2. **Five-Variable and Four-Variable Non-Shannon Inequalities (`FiveVarEntropy`, `MatusAndCsirmaz`, `PagedLinearForm`, `CopyTowerChecker`, `NonShannonInequalities`)**:
   Proves the infinite five-variable Matúš (2007) family and the five-variable family of E. P. Csirmaz and L. Csirmaz (2026, arXiv:2512.23316v2, §9 eq. (31)), implements block-paged sparse linear-form arithmetic (`PagedLinForm`), and verifies the four-variable Dougherty–Freiling–Zeger inequality $\mathrm{DFZ}_7$ via a copy-tower certificate.
3. **Subspace Witness Algebra & Shifted 2-Copy + $U$ Cuts (`WitnessAlgebra`, `MaskFormsAndCutSpec`, `CutBlockIndependence`, `CutSoundness`)**:
   Formalizes exact integer subspace-containment witnesses for both general abelian groups ($\mathbb{Z}$-HNF, `allowDiv2 = false`) and 2-torsion-free abelian groups (`allowDiv2 = true`) and proves Layer-1 cut soundness (`verifyCut_sound`).
4. **Symmetrized $N = 30$ Convolution Grid Verifier (`ConvolutionGrid`, `CertificateVerifier`)**:
   Combines the Layer-1 entropic cuts over a finite $N = 30$ symmetrized convolution grid (`verifyMasterGrid_sound`) with exact integer arithmetic and zero numerical integration.
5. **Kernel-Reduced Certificates & Main Assembly (`CertDataAll0`, `CertDataShared`, `CertDataTF0Ub`, `CertDataTF0Proof`, `RationalCertificates`, `Solution`, `AxiomAudit`)**:
   Verifies all local cuts and both master grids inside the Lean 4.36.0 kernel to obtain `all_abelian_pair_bound` and `two_torsion_free_pair_bound`, then applies `transfer_upper_bound` in `Solution.lean` to conclude `C3aGHR.c3a_ghr_upper_bound`.

### Arithmetic and Tactics

All finite cut cancellations, subspace-witness checks, copy-tower checks, and both $N = 30$ master grids are checked inside the Lean 4.36.0 kernel via definitional reduction (`rfl`) and `decide` (without `native_decide`); entropy, transfer, and rational-bound proofs use `simp`, `omega`, `linarith`, `ring`, `positivity`, `norm_num`, `nlinarith`, and `field_simp`.

## Scope & Limitations

- The proof holds unconditionally under standard Lean 4 foundations (`propext`, `Classical.choice`, `Quot.sound`); it explicitly certifies boundedness below and `1 ≤ pairExponent` for `pairExponent`, and certifies boundedness above (`BddAbove`) and nonnegativity (`0 ≤ C_3a`) for `C_3a` under Mathlib's `sSup ∅ = 0` convention (leaving nonemptiness of `{t | IsAdmissibleGHR t}` uncertified in this upper-bound formalization).
- Offline LP search for the exact integer dual weights lies outside Lean; every subspace witness, cut cancellation, and $N = 30$ grid bound is verified inside Lean 4.36.0.
- The upper bound $C_{3a} \le 4687684450769913/3593842235630380 \approx 1.304366$ remains above known lower bounds (around $1.21418$) and does not determine the exact values of $C_{3a}$ or $\lambda_*$.

## Building

```bash
lake build
```

## Automation & AI Assistance

Offline numerical linear-programming and tree-search scripts discovered the finite-entropy cut-tree weights, subspace witnesses, and $N = 30$ convolution grid bounds (outside the trusted base; every resulting certificate is verified inside Lean 4.36.0). AI assistance drafted and refactored the Lean 4.36.0 formalization and tactic proof scripts; see `formalization.yaml` for structured automation metadata.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
