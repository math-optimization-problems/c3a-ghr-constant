module

public import SumDiffUpperBound.EntropyAndTransfer
public import SumDiffUpperBound.RationalCertificates


@[expose] public section

open scoped Pointwise

namespace C3aGHR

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

theorem c3a_ghr_upper_bound : TargetStatement := by
  have hall : ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (X Y : Finset G),
      ((X - Y).card : ℝ) ≤
        ((X + Y).card : ℝ) ^ ((7194822468622638 : ℝ) / (4999999966830215 : ℝ)) :=
    fun X Y => CertData.all_abelian_pair_bound X Y
  have htf : ∀ {G : Type} [AddCommGroup G] [DecidableEq G],
      (∀ g : G, (2 : ℤ) • g = 0 → g = 0) →
      ∀ (X Y : Finset G),
        ((X - Y).card : ℝ) ≤
          ((X + Y).card : ℝ) ^ ((3593842235630380 : ℝ) / (2500000020490847 : ℝ)) :=
    fun h2tf X Y => CertData.two_torsion_free_pair_bound h2tf X Y
  have hZ : ∀ X Y : Finset ℤ,
      ((X - Y).card : ℝ) ≤
        ((X + Y).card : ℝ) ^ ((3593842235630380 : ℝ) / (2500000020490847 : ℝ)) :=
    htf CertChecker.twoTorsionFree_int
  have hbdd_pair :
      BddBelow {lam : ℝ | ∀ X Y : Finset ℤ, ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ lam} :=
    ⟨1, fun _ h => one_le_of_pair_bound h⟩
  have hpair_ge1 : (1 : ℝ) ≤ pairExponent :=
    le_csInf ⟨(3593842235630380 : ℝ) / (2500000020490847 : ℝ), hZ⟩
      (fun _ h => one_le_of_pair_bound h)
  have hpair_le : pairExponent ≤ (3593842235630380 : ℝ) / (2500000020490847 : ℝ) :=
    csInf_le hbdd_pair hZ
  obtain ⟨_, hbdd_ghr, hC3a_raw⟩ := transfer_upper_bound hZ
  have hC3a_nonneg : (0 : ℝ) ≤ C_3a := by
    by_cases hne : {t : ℝ | IsAdmissibleGHR t}.Nonempty
    · obtain ⟨t, ht⟩ := hne
      have h1 : (1 : ℝ) ≤ C_3a := le_trans (le_of_lt ht.1) (le_csSup hbdd_ghr ht)
      linarith
    · dsimp only [C_3a]
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hC3a_rat : (2 : ℝ) - 1 / ((3593842235630380 : ℝ) / (2500000020490847 : ℝ)) =
      (4687684450769913 : ℝ) / (3593842235630380 : ℝ) := by
    norm_num
  have hC3a_le : C_3a ≤ (4687684450769913 : ℝ) / (3593842235630380 : ℝ) := by
    rwa [hC3a_rat] at hC3a_raw
  have hC3a_lt1 : C_3a < (1304366 : ℝ) / (1000000 : ℝ) :=
    lt_of_le_of_lt hC3a_le (by norm_num)
  have hC3a_lt2 : C_3a < (1312373 : ℝ) / (1000000 : ℝ) :=
    lt_of_le_of_lt hC3a_le (by norm_num)
  exact ⟨hall, htf, hbdd_pair, hpair_ge1, hpair_le, hbdd_ghr, hC3a_nonneg, hC3a_le,
    hC3a_lt1, hC3a_lt2⟩

end C3aGHR
