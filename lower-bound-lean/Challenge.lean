module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# A strict lower bound for the GHR sum-difference constant `C₃ₐ`

For every real doubling bound `K > 1`, admissible exponents describe pairs of
nonempty finite integer sets with arbitrarily large first set, small sumset,
and a power-law lower bound on the difference set. The constant `C₃ₐ` is the
supremum of these exponents. We prove

  `1214181425095974371 / 1000000000000000000 < MaskedDigit.C3a`,

i.e. `C₃ₐ > 1.214181425095974371`.

The four concrete definitions (`sumFinset`, `diffFinset`, `GHRAdmissible`,
`C3a`) reproduce Logan Kleinwaks's Apache-2.0 definitions from
`masked-digit-sum-difference-bound`, commit
`352ab86effecb7efce415507a8c781ec158b86e0`, `RequestProject/GHRConstant.lean`
(Copyright (c) 2026 Logan Kleinwaks; see `../THIRD_PARTY_NOTICES.md`).
No definition is left open for `Solution` to fill. This file contains the
single intentional `sorry` placeholder for Palomar `comparator`;
`Solution.lean` does not import `Challenge`.
-/

namespace MaskedDigit

/-- All sums of one element from each finite integer set. -/
def sumFinset (X Y : Finset ℤ) : Finset ℤ := Finset.image₂ (· + ·) X Y

/-- All differences of one element from each finite integer set. -/
def diffFinset (X Y : Finset ℤ) : Finset ℤ := Finset.image₂ (· - ·) X Y

/-- An exponent is admissible when every `K > 1` admits a positive constant
`c`, uniform over arbitrarily large nonempty finite integer sets `X`, with a
nonempty partner `Y`, such that `|X+Y| ≤ K|X|` and `c|X+Y|^theta ≤ |X-Y|`.
The constant may depend on `K` and the exponent, but not on the size bound. -/
def GHRAdmissible (theta : ℝ) : Prop :=
  ∀ K : ℝ, 1 < K → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X Y : Finset ℤ,
    X.Nonempty ∧ Y.Nonempty ∧
    N ≤ X.card ∧
    ((sumFinset X Y).card : ℝ) ≤ K * (X.card : ℝ) ∧
    c * ((sumFinset X Y).card : ℝ) ^ theta ≤ ((diffFinset X Y).card : ℝ)

/-- The supremum of the admissible real exponents. -/
noncomputable def C3a : ℝ := sSup {theta : ℝ | GHRAdmissible theta}

end MaskedDigit

namespace PalomarC3a

/-- The strict lower bound `C₃ₐ > 1.214181425095974371`. -/
theorem c3a_world_record :
    (1214181425095974371 / 1000000000000000000 : ℝ) < MaskedDigit.C3a := by
  sorry

end PalomarC3a

end
