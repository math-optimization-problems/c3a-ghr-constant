# Gyarmati–Hennecart–Ruzsa Sum–Difference Constant (`C_3a`) — Lean 4.36.0 Formalizations

This repository contains two Lean 4.36.0 (`Mathlib v4.36.0`) formalizations for the Gyarmati–Hennecart–Ruzsa sum–difference constant `C_3a` ([`teorth/optimizationproblems` constant `3a`](https://teorth.github.io/optimizationproblems/constants/3a.html)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in `Solution.lean` and proof modules and zero `native_decide`.

## Packages

- [`lower-bound-lean/`](lower-bound-lean/) — **Lower bound $C_{3a} > 1214181425095974371/10^{18} = 1.214181425095974371$** (`PalomarC3a.c3a_world_record`), using the verbatim `MaskedDigit.C3a` supremum definition (`∀ K > 1`) from Logan Kleinwaks (`kleinwaks/masked-digit-sum-difference-bound`, Apache-2.0; see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)). Combines the $L = 64$ geometric-chain single-set witness ($R = 1272558363897332140/10^{18}$, `C3eDual/` modules reused from the author's unpublished companion `C_3e` lower-bound formalization) with a Bertrand-prime cyclic compression transfer (`C3eDual/C3aTransfer.lean`), benchmarked against Carson Olafson's `PALOMAR-2026-10-29-000038` (`C_3a > 1.21418`) and `PALOMAR-2026-12-02-000008` (`C_3e > 1.2725583638973`). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md).
- [`upper-bound-lean/`](upper-bound-lean/) — **Upper bound $0 \le C_{3a} \le 4687684450769913/3593842235630380 < 1304366/1000000$** (`C3aGHR.c3a_ghr_upper_bound`, `PALOMAR-2026-12-16-000002 v1`), proved directly for the existential-$K$ definition of $C_{3a}$ in `constants/3a.md` via a shifted 2-Copy + $U$ non-Shannon entropic architecture over a finite $N = 30$ symmetrized convolution grid (adapting Kleinwaks 2026 `[K2026c]`, `PALOMAR-2026-09-30-000021 v1`, and Gyarmati–Hennecart–Ruzsa 2007, [doi:10.7169/facm/1229618749](https://doi.org/10.7169/facm/1229618749)). See [`upper-bound-lean/README.md`](upper-bound-lean/README.md).

### Compatibility of `C_3a` Definitions

`lower-bound-lean/` uses Kleinwaks's `∀ K > 1` admissibility condition (`MaskedDigit.GHRAdmissible`), while `upper-bound-lean/` uses the `constants/3a.md` existential-$K$ definition. Each direction targets the stronger side of the potential quantifier gap: the lower bound holds over the smaller admissible set, and the upper bound holds over the larger admissible set, so the two inequalities are mutually compatible.

## Building

```bash
cd lower-bound-lean   # or upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International). The verbatim `MaskedDigit` definitions in `lower-bound-lean/` are Copyright (c) 2026 Logan Kleinwaks under Apache-2.0 (see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)).
