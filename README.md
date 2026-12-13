# Gyarmati–Hennecart–Ruzsa Sum–Difference Constant Upper Bound (`C_3a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization establishing the unconditional rational upper bound `C3aGHR.c3a_ghr_upper_bound` for the Gyarmati–Hennecart–Ruzsa sum–difference constant `C_3a` ([`teorth/optimizationproblems` constant `3a`](https://teorth.github.io/optimizationproblems/constants/3a.html)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`.

## Provenance & Comparison Benchmarks

- **Adapted mathematical framework**: Adapts the entropic two-copy sum–difference framework and multiscale Plünnecke–Ruzsa transfer ($C_{3a} \le 2 - 1/\lambda_*$) introduced for `C_3a` upper bounds by Kleinwaks (2026) (`[K2026c]`, `PALOMAR-2026-09-30-000021 v1`, $\lambda_* \le (9451e - 3286)/(5378e + 787) \approx 1.454277449$, $C_{3a} \le (13524e - 7359)/(9451e - 3286) \approx 1.3123733021$), building on Gyarmati, Hennecart, and Ruzsa (2007) ([doi:10.7169/facm/1229618749](https://doi.org/10.7169/facm/1229618749), $C_{3a} \le 4/3$) and improving on both `[K2026c]` and the candidate bound of Lluís Eriksson (2026, `[Eri2026]`, [AIRR.SCIENCE ARR-2026-4W1AYWVB5V8819ZB](https://airr.science/papers/ARR-2026-4W1AYWVB5V8819ZB), $C_{3a} \le (1173e - 596)/(814e - 237) \approx 1.3122280616^*$).
- **Newly certified contribution**: Formalizes a shifted 2-Copy + $U$ non-Shannon entropic architecture (Matúš 2007, E. P. Csirmaz & L. Csirmaz 2026 [arXiv:2512.23316v2], $\mathrm{DFZ}_7$) over a finite $N = 30$ symmetrized convolution grid, proving unconditionally $|X - Y| \le |X + Y|^{7194822468622638 / 4999999966830215}$ (all abelian groups), $|X - Y| \le |X + Y|^{3593842235630380 / 2500000020490847}$ (2-torsion-free abelian groups), and $0 \le C_{3a} \le 4687684450769913 / 3593842235630380 < 1304366 / 1000000$ directly for the existential-$K$ definition of $C_{3a}$ in `constants/3a.md`.

## Repository Layout

- [`upper-bound-lean/`](upper-bound-lean/) — Complete Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `SumDiffUpperBound/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for the full proof architecture, verification tactics, and scope/limitations.
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).

## Building

```bash
cd upper-bound-lean
lake build
```

## Automation & AI Assistance

Offline numerical linear-programming and tree-search scripts discovered the finite-entropy cut-tree weights, subspace witnesses, and $N = 30$ convolution grid bounds (the offline search code is outside the trusted base; every resulting rational/integer certificate is verified inside Lean 4.36.0). AI assistance was used to draft and refactor the Lean 4.36.0 formalization and tactic proofs. See [`upper-bound-lean/formalization.yaml`](upper-bound-lean/formalization.yaml) for structured metadata.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
