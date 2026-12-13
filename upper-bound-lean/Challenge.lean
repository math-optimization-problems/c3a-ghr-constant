module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Palomar Challenge: Dual Exact Rational Upper Bounds on the Sum–Difference Exponent and `C_3a`

Formalization of `teorth/optimizationproblems` constant `3a` (the Gyarmati–Hennecart–Ruzsa
sum–difference constant `C_3a`) and the universal two-set sum–difference exponent `λ_*`
(`|X - Y| ≤ |X + Y|^λ`), certifying:

- All abelian groups (without a 2-torsion assumption, valid in every `[AddCommGroup G]`
  including `𝔽₂ⁿ`): `|X - Y| ≤ |X + Y|^(7194822468622638 / 4999999966830215)` (`≈ 1.4389645`);
- 2-torsion-free abelian groups (in particular `ℤ`):
  `|X - Y| ≤ |X + Y|^(3593842235630380 / 2500000020490847)` (`≈ 1.4375369`);
- Gyarmati–Hennecart–Ruzsa constant:
  `C_3a ≤ 4687684450769913 / 3593842235630380 ≈ 1.304365674 < 1304366 / 1000000 < 1312373 / 1000000`.
-/

@[expose] public section

open scoped Pointwise

namespace C3aGHR

/-- A real number `t` is an admissible Gyarmati–Hennecart–Ruzsa exponent
(`teorth/optimizationproblems` constant `C_3a`) if `t > 1` and there exist `K > 0`
and `c > 0` such that for every `n₀ : ℕ` there exist finite `A, B ⊂ ℤ` with `B` nonempty,
`|A| ≥ n₀`, `|A + B| ≤ K |A|`, and `|A - B| ≥ c |A + B|^t`. -/
def IsAdmissibleGHR (t : ℝ) : Prop :=
  1 < t ∧
    ∃ K : ℝ, 0 < K ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ n₀ : ℕ, ∃ A B : Finset ℤ,
          B.Nonempty ∧ n₀ ≤ A.card ∧
          ((A + B).card : ℝ) ≤ K * (A.card : ℝ) ∧
          c * ((A + B).card : ℝ) ^ t ≤ ((A - B).card : ℝ)

/-- The Gyarmati–Hennecart–Ruzsa constant `C_3a`: supremum of admissible exponents
(with the Lean/Mathlib convention `sSup ∅ = 0`). -/
noncomputable def C_3a : ℝ :=
  sSup {t : ℝ | IsAdmissibleGHR t}

/-- The unrestricted integer two-set sum–difference exponent `λ_*`:
infimum of `λ ∈ ℝ` such that `|X - Y| ≤ |X + Y|^λ` for all finite `X, Y ⊂ ℤ`. -/
noncomputable def pairExponent : ℝ :=
  sInf {lam : ℝ | ∀ X Y : Finset ℤ, ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ lam}

/-- Principal statement:
1. Universal all-abelian-groups pair bound `|X - Y| ≤ |X + Y|^(7194822468622638 / 4999999966830215)`;
2. 2-torsion-free abelian groups pair bound `|X - Y| ≤ |X + Y|^(3593842235630380 / 2500000020490847)`;
3. Boundedness below and exact rational bound on `pairExponent` (`1 ≤ pairExponent ≤ 1.43753688...`);
4. Boundedness above, nonnegativity (under `sSup ∅ = 0`), and exact rational upper bound on `C_3a` (`0 ≤ C_3a ≤ 1.304365674... < 1.304366 < 1.312373`). -/
abbrev TargetStatement : Prop :=
  (∀ {G : Type} [AddCommGroup G] [DecidableEq G] (X Y : Finset G),
    ((X - Y).card : ℝ) ≤
      ((X + Y).card : ℝ) ^ ((7194822468622638 : ℝ) / (4999999966830215 : ℝ))) ∧
  (∀ {G : Type} [AddCommGroup G] [DecidableEq G],
    (∀ g : G, (2 : ℤ) • g = 0 → g = 0) →
    ∀ (X Y : Finset G),
      ((X - Y).card : ℝ) ≤
        ((X + Y).card : ℝ) ^ ((3593842235630380 : ℝ) / (2500000020490847 : ℝ))) ∧
  BddBelow {lam : ℝ | ∀ X Y : Finset ℤ, ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ lam} ∧
  (1 : ℝ) ≤ pairExponent ∧
  pairExponent ≤ (3593842235630380 : ℝ) / (2500000020490847 : ℝ) ∧
  BddAbove {t : ℝ | IsAdmissibleGHR t} ∧
  (0 : ℝ) ≤ C_3a ∧
  C_3a ≤ (4687684450769913 : ℝ) / (3593842235630380 : ℝ) ∧
  C_3a < (1304366 : ℝ) / (1000000 : ℝ) ∧
  C_3a < (1312373 : ℝ) / (1000000 : ℝ)

/-- Advertised theorem for Palomar Comparator verification. -/
theorem c3a_ghr_upper_bound : TargetStatement := by
  sorry

end C3aGHR
