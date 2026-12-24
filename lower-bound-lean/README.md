# Lower Bound $C_{3a} > 1.214181425095974371$

Lean 4.36.0 + Mathlib v4.36.0 formalization proving the strict lower bound

$$\frac{1214181425095974371}{10^{18}} < C_{3a}$$

via `PalomarC3a.c3a_world_record` in `Solution.lean`, using the verbatim
`MaskedDigit.C3a` supremum definition from `kleinwaks/masked-digit-sum-difference-bound`.

## Proof Architecture

1. **Single-set sum-difference witness (`C3eDual/Defs.lean`, `C3eDual/Alphabet.lean`, `C3eDual/Semigroup72.lean`, `C3eDual/FreimanLattice.lean`, `C3eDual/FiniteCounting.lean`)**:
   Uses the `C3eDual` single-set modules (reused from G. Du's unpublished
   companion $C_{3e}$ lower-bound formalization targeting
   `teorth/optimizationproblems` constant `3e`) to build an $L = 64$ resonant
   geometric-chain alphabet $x \mapsto \sum_{i=0}^{63} A^{63-i} B^i x_i$
   ($A = 14149$, $B = 14184$) over
   $M_1 = \{71 s + 72 t : s, t \in \langle 4, 5 \rangle \cap [0, 250]\}$
   with unequal digit costs and carries out two-temperature finite-$N$ counting.
2. **Partition-function dominance (`C3eDual/ZSumBound.lean`, `C3eDual/DiffBuckets.lean`, `C3eDual/BucketCert.lean`, `C3eDual/PoincareTail.lean`, `C3eDual/MasterDiffBound.lean`, `C3eDual/Strip*.lean`, `C3eDual/NumericHelpers.lean`, `C3eDual/NumericCert.lean`)**:
   Certifies $(Z_{\mathrm{sum}}(\beta_S))^R < Z_{\mathrm{diff}}(\beta_D)$
   at $R = 1272558363897332140 / 10^{18}$ via sharded residue-mod-72 strip
   bounds, a Poincaré tail bound, and outward-rounded kernel-checked arithmetic,
   yielding `C3eDual.c3e_finset_record`: a nonempty `S : Finset ℤ` with
   $|S + S|^R < |S - S|$.
3. **Bertrand-prime cyclic compression and GHR transfer (`C3eDual/C3aTransfer.lean`, `Solution.lean`)**:
   Proves `C3eDual.bddAbove_GHRAdmissible`, the base-$q$ dilution lemma
   `C3eDual.ghr_baseQ_admissible`, and the general transfer theorem
   `C3eDual.c3a_gt_two_sub_inv_of_finset` (via Bertrand's postulate, linear
   hashing modulo a prime $p \in (d^m, 2 d^m]$, and a Cauchy-Schwarz collision
   lower bound), establishing $C_{3a} > 2 - 1 / R > 1214181425095974371 / 10^{18}$.

## Verification

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

- `Challenge.lean` imports only the targeted Mathlib modules needed for the
  statement (zero local imports) and contains the target statement with a
  `sorry` placeholder for Palomar comparator.
- `Solution.lean` does not import `Challenge.lean` and proves
  `PalomarC3a.c3a_world_record` with zero `sorry` and zero `native_decide`.
- `comparator.json` configures Palomar comparator checking between
  `Challenge.lean` and `Solution.lean`.

## Scope and Limitations

- The exact transfer ratio $2 - 1/R = 1545116727794664280 / 1272558363897332140
  \approx 1.214181425095974371016\dots$ is truncated to 18 decimal digits in
  `PalomarC3a.c3a_world_record`.
- The transfer proof `C3eDual.c3a_gt_two_sub_inv_of_finset` establishes
  existence of a good prime-modulus linear hash via averaging rather than
  exhibiting a printed base-$q$ integer witness table.
- Compared with Carson Olafson's `PALOMAR-2026-10-29-000038 v1` (`[O2026]`,
  printed as $C_{3a} > 1.21418$ using Logan Kleinwaks's `MaskedDigit.C3a`
  interface from `kleinwaks/masked-digit-sum-difference-bound`, `[K2026b]`),
  applying $2 - 1/R$ to Carson Olafson's printed $C_{3e}$ bound
  $1.2725583638973$ (`PALOMAR-2026-12-02-000008 v1`, `[O2026b]`,
  `carson-olaf/c3e-projected-semigroup-bound@b11c5e3fc54dce67422aff1229b50216c36111f0`)
  gives $\approx 1.21418142509595$, so this bound exceeds that transferred value
  by only $\approx 2 \times 10^{-14}$. The identifier `PalomarC3a.c3a_world_record`
  is retained to match `comparator.json` and does not by itself claim a record
  over unprinted precision of prior constructions.
- Modules in `C3eDual/` carry the `C3eDual` namespace because they are carried
  over directly from G. Du's unpublished companion $C_{3e}$ lower-bound
  formalization (`teorth/optimizationproblems` constant `3e`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under CC-BY-NC-SA-4.0 (see
[../LICENSE](../LICENSE)). The verbatim `MaskedDigit` definitions are
Copyright (c) 2026 Logan Kleinwaks under Apache-2.0 (see
[../THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md)).
