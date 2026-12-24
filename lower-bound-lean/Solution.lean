module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
import C3eDual.NumericCert
import C3eDual.C3aTransfer
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MaskedDigit

def sumFinset (X Y : Finset ℤ) : Finset ℤ := Finset.image₂ (· + ·) X Y

def diffFinset (X Y : Finset ℤ) : Finset ℤ := Finset.image₂ (· - ·) X Y

def GHRAdmissible (theta : ℝ) : Prop :=
  ∀ K : ℝ, 1 < K → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X Y : Finset ℤ,
    X.Nonempty ∧ Y.Nonempty ∧
    N ≤ X.card ∧
    ((sumFinset X Y).card : ℝ) ≤ K * (X.card : ℝ) ∧
    c * ((sumFinset X Y).card : ℝ) ^ theta ≤ ((diffFinset X Y).card : ℝ)

noncomputable def C3a : ℝ := sSup {theta : ℝ | GHRAdmissible theta}

end MaskedDigit

private theorem maskedDigit_C3a_eq : MaskedDigit.C3a = C3eDual.C3a := by
  have hsum : MaskedDigit.sumFinset = C3eDual.sumFinset :=
    funext₂ fun X Y => (C3eDual.sumFinset_def X Y).symm
  have hdiff : MaskedDigit.diffFinset = C3eDual.diffFinset :=
    funext₂ fun X Y => (C3eDual.diffFinset_def X Y).symm
  have hadm : MaskedDigit.GHRAdmissible = C3eDual.GHRAdmissible := by
    funext theta
    rw [C3eDual.GHRAdmissible_def]
    dsimp only [MaskedDigit.GHRAdmissible]
    rw [hsum, hdiff]
  rw [C3eDual.C3a_def]
  dsimp only [MaskedDigit.C3a]
  rw [hadm]

namespace PalomarC3a

theorem c3a_world_record :
    (1214181425095974371 / 1000000000000000000 : ℝ) < MaskedDigit.C3a := by
  rcases C3eDual.c3e_finset_record with ⟨S, hSne, hlt⟩
  rw [C3eDual.paramRNum_def, C3eDual.paramRDen_def] at hlt
  push_cast at hlt
  have hR : (1 : ℝ) < (1272558363897332140 : ℝ) / (1000000000000000000 : ℝ) := by
    norm_num
  have htrans := C3eDual.c3a_gt_two_sub_inv_of_finset hSne hR hlt
  have hnum : (1214181425095974371 / 1000000000000000000 : ℝ) <
      2 - 1 / ((1272558363897332140 : ℝ) / (1000000000000000000 : ℝ)) := by
    norm_num
  rw [maskedDigit_C3a_eq]
  exact hnum.trans htrans

end PalomarC3a

end
