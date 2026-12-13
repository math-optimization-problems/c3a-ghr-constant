module

public import SumDiffUpperBound.FiveVarEntropy


@[expose] public section

open scoped BigOperators Classical

namespace C3aGHR

namespace NonShannon

open FinProb

section MatusCsirmaz

variable {Ω : Type*} {α β γ δ ε : Type v} [Fintype Ω]

private lemma fiveVar_sw_rewrites (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) :
    h5 μ a c b d z 1 = h5 μ a b c d z 1 ∧ h5 μ a c b d z 2 = h5 μ a b c d z 4 ∧
    h5 μ a c b d z 3 = h5 μ a b c d z 5 ∧ h5 μ a c b d z 4 = h5 μ a b c d z 2 ∧
    h5 μ a c b d z 5 = h5 μ a b c d z 3 ∧ h5 μ a c b d z 6 = h5 μ a b c d z 6 ∧
    h5 μ a c b d z 7 = h5 μ a b c d z 7 ∧ h5 μ a c b d z 8 = h5 μ a b c d z 8 ∧
    h5 μ a c b d z 9 = h5 μ a b c d z 9 ∧ h5 μ a c b d z 10 = h5 μ a b c d z 12 ∧
    h5 μ a c b d z 11 = h5 μ a b c d z 13 ∧ h5 μ a c b d z 12 = h5 μ a b c d z 10 ∧
    h5 μ a c b d z 13 = h5 μ a b c d z 11 ∧ h5 μ a c b d z 16 = h5 μ a b c d z 16 ∧
    h5 μ a c b d z 17 = h5 μ a b c d z 17 ∧ h5 μ a c b d z 18 = h5 μ a b c d z 20 ∧
    h5 μ a c b d z 19 = h5 μ a b c d z 21 := by
  have s := h5_swap_bc μ a b c d z
  exact ⟨s 1 1 rfl rfl rfl rfl rfl, s 2 4 rfl rfl rfl rfl rfl, s 3 5 rfl rfl rfl rfl rfl,
    s 4 2 rfl rfl rfl rfl rfl, s 5 3 rfl rfl rfl rfl rfl, s 6 6 rfl rfl rfl rfl rfl,
    s 7 7 rfl rfl rfl rfl rfl, s 8 8 rfl rfl rfl rfl rfl, s 9 9 rfl rfl rfl rfl rfl,
    s 10 12 rfl rfl rfl rfl rfl, s 11 13 rfl rfl rfl rfl rfl, s 12 10 rfl rfl rfl rfl rfl,
    s 13 11 rfl rfl rfl rfl rfl, s 16 16 rfl rfl rfl rfl rfl, s 17 17 rfl rfl rfl rfl rfl,
    s 18 20 rfl rfl rfl rfl rfl, s 19 21 rfl rfl rfl rfl rfl⟩

private lemma fiveVar_condz_rewrites (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) :
    let az := fun ω => (a ω, z ω); let bz := fun ω => (b ω, z ω)
    let cz := fun ω => (c ω, z ω); let dz := fun ω => (d ω, z ω)
    h5 μ az bz cz dz cz 1 = h5 μ a b c d z 17 ∧ h5 μ az bz cz dz cz 2 = h5 μ a b c d z 18 ∧
    h5 μ az bz cz dz cz 3 = h5 μ a b c d z 19 ∧ h5 μ az bz cz dz cz 4 = h5 μ a b c d z 20 ∧
    h5 μ az bz cz dz cz 5 = h5 μ a b c d z 21 ∧ h5 μ az bz cz dz cz 6 = h5 μ a b c d z 22 ∧
    h5 μ az bz cz dz cz 7 = h5 μ a b c d z 23 ∧ h5 μ az bz cz dz cz 8 = h5 μ a b c d z 24 ∧
    h5 μ az bz cz dz cz 9 = h5 μ a b c d z 25 ∧ h5 μ az bz cz dz cz 10 = h5 μ a b c d z 26 ∧
    h5 μ az bz cz dz cz 11 = h5 μ a b c d z 27 ∧ h5 μ az bz cz dz cz 12 = h5 μ a b c d z 28 ∧
    h5 μ az bz cz dz cz 13 = h5 μ a b c d z 29 ∧ h5 μ az bz cz dz cz 16 = h5 μ a b c d z 20 ∧
    h5 μ az bz cz dz cz 17 = h5 μ a b c d z 21 ∧ h5 μ az bz cz dz cz 18 = h5 μ a b c d z 22 ∧
    h5 μ az bz cz dz cz 19 = h5 μ a b c d z 23 := by
  have hc := h5_cond_z μ a b c d z
  exact ⟨hc 1 17 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 2 18 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 3 19 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 4 20 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 5 21 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 6 22 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 7 23 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 8 24 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 9 25 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 10 26 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 11 27 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 12 28 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 13 29 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 16 20 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 17 21 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 18 22 rfl rfl (by decide) rfl (by decide) (by omega),
    hc 19 23 rfl rfl (by decide) rfl (by decide) (by omega)⟩

theorem matus5_ineq (k : ℕ) :
    ∀ {Ω : Type u} {α β γ δ ε : Type v} [Fintype Ω] (μ : FinProb Ω)
      (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε),
      0 ≤ M5 k μ a b c d z ∧ 0 ≤ M5Sw k μ a b c d z := by
  induction k with
  | zero =>
    intro Ω α β γ δ ε _ μ a b c d z
    exact ⟨by simp only [M5, Nat.cast_zero, zero_mul, Nat.zero_sub, Nat.zero_div, add_zero]; exact cmi5_nonneg μ a b c d z 2 16 1,
           by simp only [M5Sw, Nat.cast_zero, zero_mul, Nat.zero_sub, Nat.zero_div, add_zero]; exact cmi5_nonneg μ a b c d z 2 16 1⟩
  | succ k ih =>
    intro Ω α β γ δ ε _ μ a b c d z
    obtain ⟨μ', habcd, habz, hci⟩ := copy5_over_ab μ a b c d z
    let a' := fun ω : Ω × Ω => a ω.1; let b' := fun ω : Ω × Ω => b ω.1
    let c' := fun ω : Ω × Ω => c ω.1; let d' := fun ω : Ω × Ω => d ω.1
    let z' := fun ω : Ω × Ω => z ω.2
    have hM_eq : M5 (k + 1) μ a b c d z = M5 (k + 1) μ' a' b' c' d' z' := by
      unfold M5 ing5 cmi5; norm_num
      rw [habcd 1 (by omega), habcd 2 (by omega), habcd 3 (by omega), habcd 4 (by omega),
          habcd 5 (by omega), habcd 6 (by omega), habcd 7 (by omega), habcd 8 (by omega),
          habcd 9 (by omega), habcd 10 (by omega), habcd 11 (by omega), habcd 12 (by omega),
          habz 16 (by simp), habz 17 (by simp), habz 18 (by simp), habz 19 (by simp), h5_zero, h5_zero]
    have hMSw_eq : M5Sw (k + 1) μ a b c d z = M5Sw (k + 1) μ' a' b' c' d' z' := by
      unfold M5Sw ing5Sw cmi5; norm_num
      rw [habcd 1 (by omega), habcd 2 (by omega), habcd 3 (by omega), habcd 4 (by omega),
          habcd 5 (by omega), habcd 6 (by omega), habcd 7 (by omega), habcd 8 (by omega),
          habcd 9 (by omega), habcd 10 (by omega), habcd 12 (by omega), habcd 13 (by omega),
          habz 16 (by simp), habz 17 (by simp), habz 18 (by simp), habz 19 (by simp), h5_zero, h5_zero]
    obtain ⟨ihM, ihMSw⟩ := ih μ' a' c' b' d' z'
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs16, hs17, hs18, hs19⟩ :=
      fiveVar_sw_rewrites μ' a' b' c' d' z'
    have hnn := cmi5_nonneg μ' a' b' c' d' z'
    have hk_nn : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) := by positivity
    have hcom : 0 ≤ (2 * (k : ℝ) + 1) * (cmi5 μ' a' b' c' d' z' 1 2 20 +
        cmi5 μ' a' b' c' d' z' 4 16 2 + cmi5 μ' a' b' c' d' z' 8 16 7) :=
      mul_nonneg hk_nn (by linarith [hnn 1 2 20, hnn 4 16 2, hnn 8 16 7])
    constructor
    · rw [hM_eq]
      have hid : M5 (k + 1) μ' a' b' c' d' z' = M5Sw k μ' a' c' b' d' z' +
          (2 * (k : ℝ) + 1) * (cmi5 μ' a' b' c' d' z' 1 2 20 +
            cmi5 μ' a' b' c' d' z' 4 16 2 + cmi5 μ' a' b' c' d' z' 8 16 7) +
          cmi5 μ' a' b' c' d' z' 1 2 24 + cmi5 μ' a' b' c' d' z' 1 16 12 +
          cmi5 μ' a' b' c' d' z' 2 16 13 + cmi5 μ' a' b' c' d' z' 4 8 16 +
          cmi5 μ' a' b' c' d' z' 4 16 11 + cmi5 μ' a' b' c' d' z' 8 16 1 +
          cmi5 μ' a' b' c' d' z' 8 16 2 - (2 * (k : ℝ) + 3) * cmi5 μ' a' b' c' d' z' 12 16 3 := by
        unfold M5 M5Sw ing5 ing5Sw cmi5; rw [choose2_cast (k + 1), choose2_cast k]; norm_num
        rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs12, hs13, hs16, hs17, hs18, hs19, h5_zero, h5_zero]
        ring
      rw [hid, hci]
      linarith [hnn 1 2 24, hnn 1 16 12, hnn 2 16 13, hnn 4 8 16, hnn 4 16 11, hnn 8 16 1, hnn 8 16 2]
    · rw [hMSw_eq]
      have hid : M5Sw (k + 1) μ' a' b' c' d' z' = M5 k μ' a' c' b' d' z' +
          (2 * (k : ℝ) + 1) * (cmi5 μ' a' b' c' d' z' 1 2 20 +
            cmi5 μ' a' b' c' d' z' 4 16 2 + cmi5 μ' a' b' c' d' z' 8 16 7) +
          cmi5 μ' a' b' c' d' z' 1 4 24 + cmi5 μ' a' b' c' d' z' 1 16 10 +
          cmi5 μ' a' b' c' d' z' 2 8 16 + cmi5 μ' a' b' c' d' z' 2 16 13 +
          cmi5 μ' a' b' c' d' z' 4 16 11 + cmi5 μ' a' b' c' d' z' 8 16 1 +
          cmi5 μ' a' b' c' d' z' 8 16 4 - (2 * (k : ℝ) + 3) * cmi5 μ' a' b' c' d' z' 12 16 3 := by
        unfold M5 M5Sw ing5 ing5Sw cmi5; rw [choose2_cast (k + 1), choose2_cast k]; norm_num
        rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs16, hs17, hs18, hs19, h5_zero, h5_zero]
        ring
      rw [hid, hci]
      linarith [hnn 1 4 24, hnn 1 16 10, hnn 2 8 16, hnn 2 16 13, hnn 4 16 11, hnn 8 16 1, hnn 8 16 4]

theorem csirmaz5_ineq (k : ℕ) :
    ∀ {Ω : Type u} {α β γ δ ε : Type v} [Fintype Ω] (μ : FinProb Ω)
      (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε),
      0 ≤ C5 k μ a b c d z ∧ 0 ≤ C5Sw k μ a b c d z := by
  induction k with
  | zero =>
    intro Ω α β γ δ ε _ μ a b c d z
    exact ⟨by simp only [C5, Nat.cast_zero, zero_mul, Nat.zero_sub, Nat.zero_div, add_zero]; exact cmi5_nonneg μ a b c d z 1 2 16,
           by simp only [C5Sw, Nat.cast_zero, zero_mul, Nat.zero_sub, Nat.zero_div, add_zero]; exact cmi5_nonneg μ a b c d z 1 2 16⟩
  | succ k ih =>
    intro Ω α β γ δ ε _ μ a b c d z
    obtain ⟨μ', habcd, habz, hci⟩ := copy5_over_ab μ a b c d z
    let a' := fun ω : Ω × Ω => a ω.1; let b' := fun ω : Ω × Ω => b ω.1
    let c' := fun ω : Ω × Ω => c ω.1; let d' := fun ω : Ω × Ω => d ω.1
    let z' := fun ω : Ω × Ω => z ω.2
    have hC_eq : C5 (k + 1) μ a b c d z = C5 (k + 1) μ' a' b' c' d' z' := by
      unfold C5 ing5 cmi5; norm_num
      rw [habcd 1 (by omega), habcd 2 (by omega), habcd 3 (by omega), habcd 4 (by omega),
          habcd 5 (by omega), habcd 6 (by omega), habcd 7 (by omega), habcd 8 (by omega),
          habcd 9 (by omega), habcd 10 (by omega), habcd 11 (by omega), habcd 12 (by omega),
          habz 16 (by simp), habz 17 (by simp), habz 18 (by simp), habz 19 (by simp), h5_zero, h5_zero]
    have hCSw_eq : C5Sw (k + 1) μ a b c d z = C5Sw (k + 1) μ' a' b' c' d' z' := by
      unfold C5Sw ing5Sw cmi5; norm_num
      rw [habcd 1 (by omega), habcd 2 (by omega), habcd 3 (by omega), habcd 4 (by omega),
          habcd 5 (by omega), habcd 6 (by omega), habcd 7 (by omega), habcd 8 (by omega),
          habcd 9 (by omega), habcd 10 (by omega), habcd 12 (by omega), habcd 13 (by omega),
          habz 16 (by simp), habz 17 (by simp), habz 18 (by simp), habz 19 (by simp), h5_zero, h5_zero]
    obtain ⟨ihC, ihCSw⟩ := ih μ' (fun ω => (a' ω, z' ω)) (fun ω => (b' ω, z' ω))
      (fun ω => (c' ω, z' ω)) (fun ω => (d' ω, z' ω)) (fun ω => (c' ω, z' ω))
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc16, hc17, hc18, hc19⟩ :=
      fiveVar_condz_rewrites μ' a' b' c' d' z'
    have hnn := cmi5_nonneg μ' a' b' c' d' z'
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have htri : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by positivity
    have hsq : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by positivity
    have hcom2 : 0 ≤ (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) *
        (cmi5 μ' a' b' c' d' z' 4 16 1 + cmi5 μ' a' b' c' d' z' 4 16 2) :=
      mul_nonneg htri (by linarith [hnn 4 16 1, hnn 4 16 2])
    have hcom3 : 0 ≤ ((k : ℝ) + 1) ^ 2 * cmi5 μ' a' b' c' d' z' 8 16 7 :=
      mul_nonneg hsq (hnn 8 16 7)
    constructor
    · rw [hC_eq]
      have hid : C5 (k + 1) μ' a' b' c' d' z' =
          C5 k μ' (fun ω => (a' ω, z' ω)) (fun ω => (b' ω, z' ω))
            (fun ω => (c' ω, z' ω)) (fun ω => (d' ω, z' ω)) (fun ω => (c' ω, z' ω)) +
          cmi5 μ' a' b' c' d' z' 1 2 24 + cmi5 μ' a' b' c' d' z' 4 8 16 +
          ((k : ℝ) + 1) * (cmi5 μ' a' b' c' d' z' 1 16 12 + cmi5 μ' a' b' c' d' z' 2 16 13 +
            cmi5 μ' a' b' c' d' z' 4 16 11 + cmi5 μ' a' b' c' d' z' 8 16 1 +
            cmi5 μ' a' b' c' d' z' 8 16 2) +
          (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (cmi5 μ' a' b' c' d' z' 4 16 1 + cmi5 μ' a' b' c' d' z' 4 16 2) +
          ((k : ℝ) + 1) ^ 2 * cmi5 μ' a' b' c' d' z' 8 16 7 -
          (((k : ℝ) + 1) * ((k : ℝ) + 3)) * cmi5 μ' a' b' c' d' z' 12 16 3 := by
        unfold C5 ing5 cmi5; rw [choose2_cast (k + 1), choose2_cast k]; norm_num
        rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc16, hc17, hc18, hc19, h5_zero, h5_zero]
        ring
      rw [hid, hci]
      have hm1 : 0 ≤ ((k : ℝ) + 1) * (cmi5 μ' a' b' c' d' z' 1 16 12 + cmi5 μ' a' b' c' d' z' 2 16 13 +
          cmi5 μ' a' b' c' d' z' 4 16 11 + cmi5 μ' a' b' c' d' z' 8 16 1 + cmi5 μ' a' b' c' d' z' 8 16 2) :=
        mul_nonneg hk1 (by linarith [hnn 1 16 12, hnn 2 16 13, hnn 4 16 11, hnn 8 16 1, hnn 8 16 2])
      linarith [hnn 1 2 24, hnn 4 8 16]
    · rw [hCSw_eq]
      have hid : C5Sw (k + 1) μ' a' b' c' d' z' =
          C5Sw k μ' (fun ω => (a' ω, z' ω)) (fun ω => (b' ω, z' ω))
            (fun ω => (c' ω, z' ω)) (fun ω => (d' ω, z' ω)) (fun ω => (c' ω, z' ω)) +
          cmi5 μ' a' b' c' d' z' 1 4 24 + cmi5 μ' a' b' c' d' z' 2 8 16 +
          ((k : ℝ) + 1) * (cmi5 μ' a' b' c' d' z' 1 16 10 + cmi5 μ' a' b' c' d' z' 2 16 13 +
            cmi5 μ' a' b' c' d' z' 4 16 11 + cmi5 μ' a' b' c' d' z' 8 16 1 +
            cmi5 μ' a' b' c' d' z' 8 16 4) +
          (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (cmi5 μ' a' b' c' d' z' 4 16 1 + cmi5 μ' a' b' c' d' z' 4 16 2) +
          ((k : ℝ) + 1) ^ 2 * cmi5 μ' a' b' c' d' z' 8 16 7 -
          (((k : ℝ) + 1) * ((k : ℝ) + 3)) * cmi5 μ' a' b' c' d' z' 12 16 3 := by
        unfold C5Sw ing5Sw cmi5; rw [choose2_cast (k + 1), choose2_cast k]; norm_num
        rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13, hc16, hc17, hc18, hc19, h5_zero, h5_zero]
        ring
      rw [hid, hci]
      have hm1 : 0 ≤ ((k : ℝ) + 1) * (cmi5 μ' a' b' c' d' z' 1 16 10 + cmi5 μ' a' b' c' d' z' 2 16 13 +
          cmi5 μ' a' b' c' d' z' 4 16 11 + cmi5 μ' a' b' c' d' z' 8 16 1 + cmi5 μ' a' b' c' d' z' 8 16 4) :=
        mul_nonneg hk1 (by linarith [hnn 1 16 10, hnn 2 16 13, hnn 4 16 11, hnn 8 16 1, hnn 8 16 4])
      linarith [hnn 1 4 24, hnn 2 8 16]

end MatusCsirmaz

end NonShannon

end C3aGHR
