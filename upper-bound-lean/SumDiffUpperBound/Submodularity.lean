module

public import SumDiffUpperBound.FinProbSpaces


@[expose] public section

open scoped BigOperators Classical
open Finset

namespace C3aGHR

namespace FinProb

section Submodularity

variable {Ω Ω₁ Ω₂ Ω₃ α β γ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]

lemma H_prod (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (X : Ω₁ → α) (Y : Ω₂ → β) :
    H (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) = H μ₁ X + H μ₂ Y := by
  let SA : Finset α := Finset.univ.image X
  let SB : Finset β := Finset.univ.image Y
  rw [H_eq_sum_of_superset (μ₁.prod μ₂) _ (SA ×ˢ SB) fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ _),
        Finset.mem_image_of_mem Y (Finset.mem_univ _)⟩,
    Finset.sum_product]
  have hterm : ∀ a b, Real.negMulLog (mass (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) (a, b)) =
      mass μ₂ Y b * Real.negMulLog (mass μ₁ X a) + mass μ₁ X a * Real.negMulLog (mass μ₂ Y b) :=
    fun a b => by rw [mass_prod, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsA : ∑ a ∈ SA, mass μ₁ X a = 1 :=
    sum_mass_eq_one_of_superset μ₁ X SA fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ _)
  have hsB : ∑ b ∈ SB, mass μ₂ Y b = 1 :=
    sum_mass_eq_one_of_superset μ₂ Y SB fun ω _ => Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hHA := H_eq_sum_of_superset μ₁ X SA fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ _)
  have hHB := H_eq_sum_of_superset μ₂ Y SB fun ω _ => Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hL : ∑ a ∈ SA, ∑ b ∈ SB, mass μ₂ Y b * Real.negMulLog (mass μ₁ X a) = H μ₁ X := by
    simp_rw [← Finset.sum_mul, hsB, one_mul]; exact hHA.symm
  have hR : ∑ a ∈ SA, ∑ b ∈ SB, mass μ₁ X a * Real.negMulLog (mass μ₂ Y b) = H μ₂ Y := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsA, one_mul]; exact hHB.symm
  rw [hL, hR]

lemma mass_fst_eq_sum (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (a : α) :
    mass μ X a = ∑ b ∈ Finset.univ.image Y, mass μ (fun ω => (X ω, Y ω)) (a, b) := by
  simp_rw [mass_eq_sum_ite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hX : X ω = a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hX h),
      Finset.sum_eq_single (Y ω) (fun b _ hne => by simp [hX, Ne.symm hne])
        (fun hnot => absurd (Finset.mem_image_of_mem Y (Finset.mem_univ ω)) hnot)]
    simp [hX]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hX)]
    exact (Finset.sum_eq_zero fun b _ => by simp [hX]).symm

lemma mass_snd_eq_sum (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (b : β) :
    mass μ Y b = ∑ a ∈ Finset.univ.image X, mass μ (fun ω => (X ω, Y ω)) (a, b) := by
  have h := mass_fst_eq_sum μ Y X b
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  unfold mass; congr 1; ext ω; simp [Prod.ext_iff]; tauto

lemma H_submodularity (μ : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    H μ (fun ω => ((A ω, B ω), C ω)) + H μ C ≤
      H μ (fun ω => (A ω, C ω)) + H μ (fun ω => (B ω, C ω)) := by
  let SA := Finset.univ.image A
  let SB := Finset.univ.image B
  let SC := Finset.univ.image C
  let pABC := fun a b c => mass μ (fun ω => ((A ω, B ω), C ω)) ((a, b), c)
  let pAC := fun a c => mass μ (fun ω => (A ω, C ω)) (a, c)
  let pBC := fun b c => mass μ (fun ω => (B ω, C ω)) (b, c)
  let pC := fun c => mass μ C c
  have hpAC_sum : ∀ a c, pAC a c = ∑ b ∈ SB, pABC a b c := fun a c =>
    (mass_fst_eq_sum μ (fun ω => (A ω, C ω)) B (a, c)).trans
      (Finset.sum_congr rfl fun b _ => by unfold pABC mass; congr 1; ext ω; simp [Prod.ext_iff]; tauto)
  have hpBC_sum : ∀ b c, pBC b c = ∑ a ∈ SA, pABC a b c := fun b c =>
    (mass_fst_eq_sum μ (fun ω => (B ω, C ω)) A (b, c)).trans
      (Finset.sum_congr rfl fun a _ => by unfold pABC mass; congr 1; ext ω; simp [Prod.ext_iff]; tauto)
  have hpC_A : ∀ c, pC c = ∑ a ∈ SA, pAC a c := fun c => mass_snd_eq_sum μ A C c
  have hpC_B : ∀ c, pC c = ∑ b ∈ SB, pBC b c := fun c => mass_snd_eq_sum μ B C c
  have hHABC : H μ (fun ω => ((A ω, B ω), C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (-pABC a b c * Real.log (pABC a b c)) := by
    rw [H_eq_sum_of_superset _ _ ((SA ×ˢ SB) ×ˢ SC) fun ω _ =>
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem A (Finset.mem_univ _),
           Finset.mem_image_of_mem B (Finset.mem_univ _)⟩,
          Finset.mem_image_of_mem C (Finset.mem_univ _)⟩,
      Finset.sum_product, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_product]; rfl
  have hHAC : H μ (fun ω => (A ω, C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (-pABC a b c * Real.log (pAC a c)) := by
    rw [H_eq_sum_of_superset _ _ (SA ×ˢ SC) fun ω _ =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ _),
          Finset.mem_image_of_mem C (Finset.mem_univ _)⟩,
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    change Real.negMulLog (pAC a c) = _
    rw [Real.negMulLog, hpAC_sum a c, ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hHBC : H μ (fun ω => (B ω, C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (-pABC a b c * Real.log (pBC b c)) := by
    rw [H_eq_sum_of_superset _ _ (SB ×ˢ SC) fun ω _ =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ _),
          Finset.mem_image_of_mem C (Finset.mem_univ _)⟩,
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    change Real.negMulLog (pBC b c) = _
    rw [Real.negMulLog, hpBC_sum b c, ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hHC : H μ C = ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (-pABC a b c * Real.log (pC c)) := by
    rw [H_eq_sum_of_superset _ _ SC fun ω _ => Finset.mem_image_of_mem C (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change Real.negMulLog (pC c) = _
    rw [Real.negMulLog, hpC_A c, ← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [hpAC_sum a c, ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hpt : ∀ c ∈ SC, ∀ a ∈ SA, ∀ b ∈ SB,
      (-pABC a b c * Real.log (pABC a b c) + -pABC a b c * Real.log (pC c)) -
      (-pABC a b c * Real.log (pAC a c) + -pABC a b c * Real.log (pBC b c)) ≤
      (if pC c = 0 then 0 else pAC a c * pBC b c / pC c) - pABC a b c := by
    intro c _ a ha b hb
    have hpABC_nn : ∀ a b c, 0 ≤ pABC a b c := fun a b c => mass_nonneg _ _ _
    have hpAC_nn : ∀ a c, 0 ≤ pAC a c := fun a c => mass_nonneg _ _ _
    have hpBC_nn : ∀ b c, 0 ≤ pBC b c := fun b c => mass_nonneg _ _ _
    rcases eq_or_lt_of_le (hpABC_nn a b c) with hz | hpos
    · rw [← hz]; simp only [neg_zero, zero_mul, add_zero, sub_zero]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hpAC_nn a c) (hpBC_nn b c)) (mass_nonneg _ _ _)
    · have hAC : 0 < pAC a c := by
        rw [hpAC_sum a c]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => hpABC_nn a b' c) hb)
      have hBC : 0 < pBC b c := by
        rw [hpBC_sum b c]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun a' _ => hpABC_nn a' b c) ha)
      have hC : 0 < pC c := by
        rw [hpC_A c]
        exact lt_of_lt_of_le hAC (Finset.single_le_sum (fun a' _ => hpAC_nn a' c) ha)
      rw [ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hC))]
      have hpos' : pABC a b c ≠ 0 := ne_of_gt hpos
      have hg := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by positivity : 0 < pAC a c * pBC b c / (pC c * pABC a b c)))
        (le_of_lt hpos)
      have hlhs : pABC a b c * Real.log (pAC a c * pBC b c / (pC c * pABC a b c)) =
          (-pABC a b c * Real.log (pABC a b c) + -pABC a b c * Real.log (pC c)) -
          (-pABC a b c * Real.log (pAC a c) + -pABC a b c * Real.log (pBC b c)) := by
        rw [Real.log_div (ne_of_gt (mul_pos hAC hBC)) (ne_of_gt (mul_pos hC hpos)),
          Real.log_mul (ne_of_gt hAC) (ne_of_gt hBC),
          Real.log_mul (ne_of_gt hC) hpos']
        ring
      have hrhs : pABC a b c * (pAC a c * pBC b c / (pC c * pABC a b c) - 1) =
          pAC a c * pBC b c / pC c - pABC a b c := by field_simp [ne_of_gt hC, hpos']
      rwa [hlhs, hrhs] at hg
  have hsum : (H μ (fun ω => ((A ω, B ω), C ω)) + H μ C) -
      (H μ (fun ω => (A ω, C ω)) + H μ (fun ω => (B ω, C ω))) ≤ 0 := by
    rw [hHABC, hHC, hHAC, hHBC]; simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    calc ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
          ((-pABC a b c * Real.log (pABC a b c) + -pABC a b c * Real.log (pC c)) -
           (-pABC a b c * Real.log (pAC a c) + -pABC a b c * Real.log (pBC b c)))
        ≤ ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
            ((if pC c = 0 then 0 else pAC a c * pBC b c / pC c) - pABC a b c) :=
          Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            hpt c hc a ha b hb
      _ = ∑ c ∈ SC, ((if pC c = 0 then 0 else pC c) - pC c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp_rw [Finset.sum_sub_distrib]
          have hr : ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c = pC c := by
            rw [hpC_A c]; exact Finset.sum_congr rfl fun a _ => (hpAC_sum a c).symm
          rw [hr]; congr 1
          by_cases hcz : pC c = 0
          · simp [hcz]
          · simp only [ite_eq_right_iff.mpr (fun h => absurd h hcz)]
            calc ∑ a ∈ SA, ∑ b ∈ SB, pAC a c * pBC b c / pC c
                = ∑ a ∈ SA, (pAC a c * (∑ b ∈ SB, pBC b c)) / pC c :=
                  Finset.sum_congr rfl fun a _ => by
                    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
              _ = ∑ a ∈ SA, pAC a c :=
                  Finset.sum_congr rfl fun a _ => by rw [← hpC_B c, mul_div_cancel_right₀ _ hcz]
              _ = pC c := (hpC_A c).symm
      _ = 0 := Finset.sum_eq_zero fun c _ => by split_ifs with h <;> simp [h]
  linarith

lemma H_pair_le_add (μ : FinProb Ω) (A : Ω → α) (B : Ω → β) :
    H μ (fun ω => (A ω, B ω)) ≤ H μ A + H μ B := by
  have hsub := H_submodularity μ A B (fun _ => (0 : Unit))
  have h0 : H μ (fun _ => (0 : Unit)) = 0 := H_const _ _
  have hA : H μ (fun ω => (A ω, (0 : Unit))) = H μ A :=
    H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
  have hB : H μ (fun ω => (B ω, (0 : Unit))) = H μ B :=
    H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
  have hAB : H μ (fun ω => ((A ω, B ω), (0 : Unit))) = H μ (fun ω => (A ω, B ω)) :=
    H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
  linarith

section AbelianEntropy

variable {G : Type*} [AddCommGroup G]

lemma H_indep_add_ge_left (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (U : Ω₁ → G) (V : Ω₂ → G) :
    H μ₁ U ≤ H (μ₁.prod μ₂) (fun ω => U ω.1 + V ω.2) := by
  have h1 : H (μ₁.prod μ₂) (fun ω => (U ω.1 + V ω.2, V ω.2)) =
      H (μ₁.prod μ₂) (fun ω => (U ω.1, V ω.2)) := by
    apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
    simp only [Prod.mk.injEq]
    exact ⟨fun ⟨hs, hv⟩ => ⟨add_right_cancel (hv ▸ hs), hv⟩,
           fun ⟨hu, hv⟩ => ⟨by rw [hu, hv], hv⟩⟩
  have h2 := H_pair_le_add (μ₁.prod μ₂) (fun ω => U ω.1 + V ω.2) (fun ω => V ω.2)
  have hV : H (μ₁.prod μ₂) (fun ω => V ω.2) = H μ₂ V :=
    H_eq_of_same_law (sameLaw_prod_snd μ₁ μ₂ V)
  linarith [H_prod μ₁ μ₂ U V]

lemma madiman_submodularity (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (μ₃ : FinProb Ω₃)
    (U : Ω₁ → G) (V : Ω₂ → G) (W : Ω₃ → G) :
    H ((μ₁.prod μ₂).prod μ₃) (fun ω => U ω.1.1 + V ω.1.2 + W ω.2) + H μ₂ V ≤
      H (μ₁.prod μ₂) (fun ω => U ω.1 + V ω.2) + H (μ₂.prod μ₃) (fun ω => V ω.1 + W ω.2) := by
  let μ := (μ₁.prod μ₂).prod μ₃
  have hsub := H_submodularity μ
    (fun ω => U ω.1.1) (fun ω => W ω.2) (fun ω => U ω.1.1 + V ω.1.2 + W ω.2)
  have hUVW : H μ (fun ω => ((U ω.1.1, W ω.2), U ω.1.1 + V ω.1.2 + W ω.2)) =
      H μ₁ U + H μ₂ V + H μ₃ W := by
    have hp : H μ (fun ω => ((U ω.1.1, W ω.2), U ω.1.1 + V ω.1.2 + W ω.2)) =
        H μ (fun ω => ((U ω.1.1, V ω.1.2), W ω.2)) := by
      apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
      simp only [Prod.mk.injEq]
      exact ⟨fun ⟨⟨hu, hw⟩, hsum⟩ => ⟨⟨hu, add_left_cancel (add_right_cancel (hu ▸ hw ▸ hsum))⟩, hw⟩,
             fun ⟨⟨hu, hv⟩, hw⟩ => ⟨⟨hu, hw⟩, by rw [hu, hv, hw]⟩⟩
    rw [hp, H_prod (μ₁.prod μ₂) μ₃ (fun p => (U p.1, V p.2)) W, H_prod μ₁ μ₂ U V]
  have hA : H μ (fun ω => (U ω.1.1, U ω.1.1 + V ω.1.2 + W ω.2)) =
      H μ₁ U + H (μ₂.prod μ₃) (fun p => V p.1 + W p.2) := by
    have hp : H μ (fun ω => (U ω.1.1, U ω.1.1 + V ω.1.2 + W ω.2)) =
        H μ (fun ω => (U ω.1.1, V ω.1.2 + W ω.2)) := by
      apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hsum⟩; refine ⟨hu, ?_⟩
        rw [hu, add_assoc, add_assoc] at hsum; exact add_left_cancel hsum
      · rintro ⟨hu, hvw⟩; exact ⟨hu, by rw [hu, add_assoc, add_assoc, hvw]⟩
    have hlaw : SameLaw μ (fun ω => (U ω.1.1, V ω.1.2 + W ω.2))
        (μ₁.prod (μ₂.prod μ₃)) (fun p => (U p.1, V p.2.1 + W p.2.2)) := fun v => by
      unfold mass prod
      refine Finset.sum_equiv (Equiv.prodAssoc Ω₁ Ω₂ Ω₃) (fun ω => by simp)
        (fun ω _ => mul_assoc _ _ _)
    rw [hp, H_eq_of_same_law hlaw, H_prod μ₁ (μ₂.prod μ₃) U (fun p => V p.1 + W p.2)]
  have hB : H μ (fun ω => (W ω.2, U ω.1.1 + V ω.1.2 + W ω.2)) =
      H (μ₁.prod μ₂) (fun p => U p.1 + V p.2) + H μ₃ W := by
    have hp : H μ (fun ω => (W ω.2, U ω.1.1 + V ω.1.2 + W ω.2)) =
        H μ (fun ω => (U ω.1.1 + V ω.1.2, W ω.2)) := by
      apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
      simp only [Prod.mk.injEq]
      exact ⟨fun ⟨hw, hsum⟩ => ⟨add_right_cancel (hw ▸ hsum), hw⟩,
             fun ⟨huv, hw⟩ => ⟨hw, by rw [huv, hw]⟩⟩
    rw [hp, H_prod (μ₁.prod μ₂) μ₃ (fun p => U p.1 + V p.2) W]
  linarith

end AbelianEntropy

end Submodularity

end FinProb

end C3aGHR
