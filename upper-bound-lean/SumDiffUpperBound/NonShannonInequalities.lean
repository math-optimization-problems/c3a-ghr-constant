module

public import SumDiffUpperBound.FiveVarEntropy
public import SumDiffUpperBound.MatusAndCsirmaz
public import SumDiffUpperBound.PagedLinearForm
public import SumDiffUpperBound.CopyTowerChecker


@[expose] public section

namespace C3aGHR

namespace NonShannon

open FinProb

section Dfz7Proof

private def sel7 {Ω α β γ δ : Type*}
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ)
    (r : Ω → α) (s : Ω → δ) (t : Ω → γ) (m : ℕ) (ω : Ω) :
    Option α × Option β × Option γ × Option δ × Option α × Option δ × Option γ :=
  (if m.testBit 0 then some (a ω) else none, if m.testBit 1 then some (b ω) else none,
   if m.testBit 2 then some (c ω) else none, if m.testBit 3 then some (d ω) else none,
   if m.testBit 4 then some (r ω) else none, if m.testBit 5 then some (s ω) else none,
   if m.testBit 6 then some (t ω) else none)

private lemma H_sel7_pair {Ω α β γ δ : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ)
    (r : Ω → α) (s : Ω → δ) (t : Ω → γ) (m₁ m₂ : ℕ) :
    H μ (fun ω => (sel7 a b c d r s t m₁ ω, sel7 a b c d r s t m₂ ω)) =
      H μ (sel7 a b c d r s t (m₁ ||| m₂)) := by
  apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
  simp only [sel7, Prod.mk.injEq, option_ite_eq_iff, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨ha1, hb1, hc1, hd1, hr1, hs1, ht1⟩, ⟨ha2, hb2, hc2, hd2, hr2, hs2, ht2⟩⟩
    exact ⟨fun h => h.elim ha1 ha2, fun h => h.elim hb1 hb2, fun h => h.elim hc1 hc2,
           fun h => h.elim hd1 hd2, fun h => h.elim hr1 hr2, fun h => h.elim hs1 hs2,
           fun h => h.elim ht1 ht2⟩
  · rintro ⟨ha, hb, hc, hd, hr, hs, ht⟩
    exact ⟨⟨fun h => ha (Or.inl h), fun h => hb (Or.inl h), fun h => hc (Or.inl h),
            fun h => hd (Or.inl h), fun h => hr (Or.inl h), fun h => hs (Or.inl h),
            fun h => ht (Or.inl h)⟩,
           ⟨fun h => ha (Or.inr h), fun h => hb (Or.inr h), fun h => hc (Or.inr h),
            fun h => hd (Or.inr h), fun h => hr (Or.inr h), fun h => hs (Or.inr h),
            fun h => ht (Or.inr h)⟩⟩

private lemma H_sel7_submod {Ω α β γ δ : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ)
    (r : Ω → α) (s : Ω → δ) (t : Ω → γ) (x y z : ℕ) :
    0 ≤ H μ (sel7 a b c d r s t (x ||| z)) + H μ (sel7 a b c d r s t (y ||| z)) -
        H μ (sel7 a b c d r s t (x ||| y ||| z)) - H μ (sel7 a b c d r s t z) := by
  have hsm := H_submodularity μ (sel7 a b c d r s t x) (sel7 a b c d r s t y) (sel7 a b c d r s t z)
  have h1 : H μ (fun ω => ((sel7 a b c d r s t x ω, sel7 a b c d r s t y ω), sel7 a b c d r s t z ω)) =
      H μ (fun ω => (sel7 a b c d r s t (x ||| y) ω, sel7 a b c d r s t z ω)) := by
    apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
    simp only [sel7, Prod.mk.injEq, option_ite_eq_iff, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨⟨⟨ha1, hb1, hc1, hd1, hr1, hs1, ht1⟩, ⟨ha2, hb2, hc2, hd2, hr2, hs2, ht2⟩⟩, h3⟩
      exact ⟨⟨fun h => h.elim ha1 ha2, fun h => h.elim hb1 hb2, fun h => h.elim hc1 hc2,
              fun h => h.elim hd1 hd2, fun h => h.elim hr1 hr2, fun h => h.elim hs1 hs2,
              fun h => h.elim ht1 ht2⟩, h3⟩
    · rintro ⟨⟨ha, hb, hc, hd, hr, hs, ht⟩, h3⟩
      exact ⟨⟨⟨fun h => ha (Or.inl h), fun h => hb (Or.inl h), fun h => hc (Or.inl h),
               fun h => hd (Or.inl h), fun h => hr (Or.inl h), fun h => hs (Or.inl h),
               fun h => ht (Or.inl h)⟩,
              ⟨fun h => ha (Or.inr h), fun h => hb (Or.inr h), fun h => hc (Or.inr h),
               fun h => hd (Or.inr h), fun h => hr (Or.inr h), fun h => hs (Or.inr h),
               fun h => ht (Or.inr h)⟩⟩, h3⟩
  rw [H_sel7_pair μ a b c d r s t x z, H_sel7_pair μ a b c d r s t y z,
      h1.trans (H_sel7_pair μ a b c d r s t (x ||| y) z)] at hsm
  linarith

theorem dfz7_ineq {Ω α β γ δ : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) :
    0 ≤ -3 * h4 μ a b c d 1 - 4 * h4 μ a b c d 2 + 5 * h4 μ a b c d 3 -
        3 * h4 μ a b c d 4 + 6 * h4 μ a b c d 5 + 7 * h4 μ a b c d 6 -
        8 * h4 μ a b c d 7 + 2 * h4 μ a b c d 9 + 2 * h4 μ a b c d 10 -
        2 * h4 μ a b c d 11 - 2 * h4 μ a b c d 12 := by
  obtain ⟨μ₁, h1_orig, h1_copy, h1_ci⟩ :=
    copy_lemma μ (fun ω => (a ω, d ω)) (fun ω => (b ω, c ω)) (fun _ => ())
  let a₁ := fun ω : Ω × Ω => a ω.1; let b₁ := fun ω : Ω × Ω => b ω.1
  let c₁ := fun ω : Ω × Ω => c ω.1; let d₁ := fun ω : Ω × Ω => d ω.1
  let r₁ := fun ω : Ω × Ω => a ω.2; let s₁ := fun ω : Ω × Ω => d ω.2
  obtain ⟨μ₂, h2_orig, h2_copy, h2_ci⟩ :=
    copy_lemma μ₁ c₁ (fun ω => (a₁ ω, b₁ ω, r₁ ω)) (fun ω => (d₁ ω, s₁ ω))
  let a₂ := fun ω : (Ω × Ω) × (Ω × Ω) => a₁ ω.1; let b₂ := fun ω : (Ω × Ω) × (Ω × Ω) => b₁ ω.1
  let c₂ := fun ω : (Ω × Ω) × (Ω × Ω) => c₁ ω.1; let d₂ := fun ω : (Ω × Ω) × (Ω × Ω) => d₁ ω.1
  let r₂ := fun ω : (Ω × Ω) × (Ω × Ω) => r₁ ω.1; let s₂ := fun ω : (Ω × Ω) × (Ω × Ω) => s₁ ω.1
  let t₂ := fun ω : (Ω × Ω) × (Ω × Ω) => c₁ ω.2
  have hlaw_2_to_1 : SameLaw μ₂ (fun ω => (a₂ ω, b₂ ω, c₂ ω, d₂ ω, r₂ ω, s₂ ω))
      μ₁ (fun ω => (a₁ ω, b₁ ω, c₁ ω, d₁ ω, r₁ ω, s₁ ω)) :=
    sameLaw_comp h2_orig (fun p => (p.2.1.1, p.2.1.2.1, p.1, p.2.2.1, p.2.1.2.2, p.2.2.2))
  have hlaw_1_to_0 : SameLaw μ₁ (fun ω => (a₁ ω, b₁ ω, c₁ ω, d₁ ω))
      μ (fun ω => (a ω, b ω, c ω, d ω)) :=
    sameLaw_comp h1_orig (fun p => (p.1.1, p.2.1.1, p.2.1.2, p.1.2))
  have hlaw_2_to_0 : SameLaw μ₂ (fun ω => (a₂ ω, b₂ ω, c₂ ω, d₂ ω))
      μ (fun ω => (a ω, b ω, c ω, d ω)) := fun v =>
    (sameLaw_comp hlaw_2_to_1 (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1)) v).trans (hlaw_1_to_0 v)
  have hlaw_step0 : SameLaw μ₂ (fun ω => (r₂ ω, s₂ ω, b₂ ω, c₂ ω))
      μ₂ (fun ω => (a₂ ω, d₂ ω, b₂ ω, c₂ ω)) := fun v =>
    ((sameLaw_comp hlaw_2_to_1 (fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.2.1, p.2.2.1)) v).trans
      (sameLaw_comp h1_copy (fun p => (p.1.1, p.1.2, p.2.1, p.2.2)) v)).trans
      (sameLaw_comp hlaw_2_to_0 (fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1)) v).symm
  have hlaw_step1 : SameLaw μ₂ (fun ω => (t₂ ω, a₂ ω, b₂ ω, r₂ ω))
      μ₂ (fun ω => (c₂ ω, a₂ ω, b₂ ω, r₂ ω)) := fun v =>
    (sameLaw_comp h2_copy (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2)) v).trans
      (sameLaw_comp hlaw_2_to_1 (fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2.2.1)) v).symm
  let E : MaskEntropy8 dfz7Cert.steps := {
    val := fun m => H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ m)
    val_zero := by
      have hc : sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 0 = fun _ => (none, none, none, none, none, none, none) :=
        funext fun _ => by simp [sel7]
      rw [hc]; exact H_const μ₂ _
    submod := fun x y z _ _ _ => H_sel7_submod μ₂ a₂ b₂ c₂ d₂ r₂ s₂ t₂ x y z
    ci := fun i hi => by
      have hi2 : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases hi2 with rfl | rfl
      · dsimp only; rw [show dfz7Cert.steps[0] = dfz7Step0 from rfl]
        have hm1 : (dfz7Step0.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0 ||| dfz7Step0.overMask) = 54 := rfl
        have hm2 : (dfz7Step0.oldMask ||| dfz7Step0.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0) = 63 := rfl
        rw [hm1, hm2]
        change H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 15) + H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 54) -
               H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 63) - H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 6) = 0
        have h15 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 15) =
            H μ₁ (fun ω => (((a ω.1, d ω.1), ()), (b ω.1, c ω.1))) :=
          (H_eq_of_same_partition μ₂ _ (fun ω => (a₂ ω, b₂ ω, c₂ ω, d₂ ω))
              (fun _ _ _ _ => by simp [sel7, Nat.testBit, Nat.shiftRight_eq_div_pow])).trans
            ((H_eq_of_same_law (sameLaw_comp hlaw_2_to_1 (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1)))).trans
              (H_eq_of_same_partition μ₁ _ _ (fun _ _ _ _ => by simp [a₁, b₁, c₁, d₁]; tauto)))
        have h54 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 54) =
            H μ₁ (fun ω => ((a ω.2, d ω.2), (b ω.1, c ω.1))) :=
          (H_eq_of_same_partition μ₂ _ (fun ω => (r₂ ω, s₂ ω, b₂ ω, c₂ ω))
              (fun _ _ _ _ => by simp [sel7, Nat.testBit, Nat.shiftRight_eq_div_pow]; tauto)).trans
            ((H_eq_of_same_law (sameLaw_comp hlaw_2_to_1 (fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.2.1, p.2.2.1)))).trans
              (H_eq_of_same_partition μ₁ _ _ (fun _ _ _ _ => by simp [b₁, c₁, r₁, s₁]; tauto)))
        have h63 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 63) =
            H μ₁ (fun ω => (((a ω.1, d ω.1), ()), ((a ω.2, d ω.2), (b ω.1, c ω.1)))) :=
          (H_eq_of_same_partition μ₂ _ (fun ω => (a₂ ω, b₂ ω, c₂ ω, d₂ ω, r₂ ω, s₂ ω))
              (fun _ _ _ _ => by simp [sel7, Nat.testBit, Nat.shiftRight_eq_div_pow])).trans
            ((H_eq_of_same_law hlaw_2_to_1).trans
              (H_eq_of_same_partition μ₁ _ _ (fun _ _ _ _ => by simp [a₁, b₁, c₁, d₁, r₁, s₁]; tauto)))
        have h6 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 6) = H μ₁ (fun ω => (b ω.1, c ω.1)) :=
          (H_eq_of_same_partition μ₂ _ (fun ω => (b₂ ω, c₂ ω))
              (fun _ _ _ _ => by simp [sel7, Nat.testBit, Nat.shiftRight_eq_div_pow])).trans
            (H_eq_of_same_law (sameLaw_comp hlaw_2_to_1 (fun p => (p.2.1, p.2.2.1))))
        rw [h15, h54, h63, h6]; linarith [h1_ci]
      · dsimp only; rw [show dfz7Cert.steps[1] = dfz7Step1 from rfl]
        have hm1 : (dfz7Step1.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0 ||| dfz7Step1.overMask) = 83 := rfl
        have hm2 : (dfz7Step1.oldMask ||| dfz7Step1.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0) = 127 := rfl
        rw [hm1, hm2]
        change H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 63) + H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 83) -
               H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 127) - H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 19) = 0
        have h63 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 63) =
            H μ₂ (fun ω => ((c₁ ω.1, (d₁ ω.1, s₁ ω.1)), (a₁ ω.1, b₁ ω.1, r₁ ω.1))) :=
          H_eq_of_same_partition μ₂ _ _ (fun _ _ _ _ => by simp [sel7, a₂, b₂, c₂, d₂, r₂, s₂, Nat.testBit, Nat.shiftRight_eq_div_pow]; tauto)
        have h83 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 83) =
            H μ₂ (fun ω => (c₁ ω.2, (a₁ ω.1, b₁ ω.1, r₁ ω.1))) :=
          H_eq_of_same_partition μ₂ _ _ (fun _ _ _ _ => by simp [sel7, a₂, b₂, r₂, t₂, Nat.testBit, Nat.shiftRight_eq_div_pow]; tauto)
        have h127 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 127) =
            H μ₂ (fun ω => ((c₁ ω.1, (d₁ ω.1, s₁ ω.1)), (c₁ ω.2, (a₁ ω.1, b₁ ω.1, r₁ ω.1)))) :=
          H_eq_of_same_partition μ₂ _ _ (fun _ _ _ _ => by simp [sel7, a₂, b₂, c₂, d₂, r₂, s₂, t₂, Nat.testBit, Nat.shiftRight_eq_div_pow]; tauto)
        have h19 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ 19) = H μ₂ (fun ω => (a₁ ω.1, b₁ ω.1, r₁ ω.1)) :=
          H_eq_of_same_partition μ₂ _ _ (fun _ _ _ _ => by simp [sel7, a₂, b₂, r₂, Nat.testBit, Nat.shiftRight_eq_div_pow])
        rw [h63, h83, h127, h19]; linarith [h2_ci]
    eqlaw := fun i hi m1 m2 hm1 _ hmb => by
      have hi2 : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases hi2 with rfl | rfl
      · change mapBackMask dfz7Step0 m1 = some m2 at hmb
        have hb := checkRangePow_true 8 0 checkMb0 checkMb0_all m1 (Nat.zero_le m1) (by omega)
        unfold checkMb0 at hb; rw [hmb] at hb
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h10, h13⟩, h16⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩ := hb
        let proj0 (p : α × δ × β × γ) : Option α × Option δ × Option β × Option γ :=
          (if m1.testBit 4 then some p.1 else none, if m1.testBit 5 then some p.2.1 else none,
           if m1.testBit 1 then some p.2.2.1 else none, if m1.testBit 2 then some p.2.2.2 else none)
        have hL : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ m1) = H μ₂ (fun ω => proj0 (r₂ ω, s₂ ω, b₂ ω, c₂ ω)) :=
          H_eq_of_same_partition _ _ _ fun _ _ _ _ => by
            simp only [sel7, proj0, h10, h13, h16, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; tauto
        have hM := H_eq_of_same_law (sameLaw_comp hlaw_step0 proj0)
        have hR : H μ₂ (fun ω => proj0 (a₂ ω, d₂ ω, b₂ ω, c₂ ω)) = H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ m2) :=
          H_eq_of_same_partition _ _ _ fun _ _ _ _ => by
            simp only [sel7, proj0, h20, h21, h22, h23, h24, h25, h26, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]; tauto
        exact hL.trans (hM.trans hR)
      · change mapBackMask dfz7Step1 m1 = some m2 at hmb
        have hb := checkRangePow_true 8 0 checkMb1 checkMb1_all m1 (Nat.zero_le m1) (by omega)
        unfold checkMb1 at hb; rw [hmb] at hb
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, h15⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩ := hb
        let proj1 (p : γ × α × β × α) : Option γ × Option α × Option β × Option α :=
          (if m1.testBit 6 then some p.1 else none, if m1.testBit 0 then some p.2.1 else none,
           if m1.testBit 1 then some p.2.2.1 else none, if m1.testBit 4 then some p.2.2.2 else none)
        have hL : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ m1) = H μ₂ (fun ω => proj1 (t₂ ω, a₂ ω, b₂ ω, r₂ ω)) :=
          H_eq_of_same_partition _ _ _ fun _ _ _ _ => by
            simp only [sel7, proj1, h12, h13, h15, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]; tauto
        have hM := H_eq_of_same_law (sameLaw_comp hlaw_step1 proj1)
        have hR : H μ₂ (fun ω => proj1 (c₂ ω, a₂ ω, b₂ ω, r₂ ω)) = H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ m2) :=
          H_eq_of_same_partition _ _ _ fun _ _ _ _ => by
            simp only [sel7, proj1, h20, h21, h22, h23, h24, h25, h26, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; tauto
        exact hL.trans (hM.trans hR)
  }
  have hmain := verifyCopyTower_sound dfz7Cert dfz7Cert_valid E
  have hval_eq : ∀ m : ℕ, m < 16 → E.val m = h4 μ a b c d m := fun m hm => by
    have hb4 : m.testBit 4 = false := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    have hb5 : m.testBit 5 = false := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    have hb6 : m.testBit 6 = false := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    have h1 : H μ₂ (sel7 a₂ b₂ c₂ d₂ r₂ s₂ t₂ m) = H μ₂ (sel4 a₂ b₂ c₂ d₂ m) :=
      H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp [sel7, sel4, hb4, hb5, hb6]
    have h2 : H μ₂ (sel4 a₂ b₂ c₂ d₂ m) = H μ (sel4 a b c d m) :=
      H_eq_of_same_law (sameLaw_comp hlaw_2_to_0 (fun p =>
        (if m.testBit 0 then some p.1 else none, if m.testBit 1 then some p.2.1 else none,
         if m.testBit 2 then some p.2.2.1 else none, if m.testBit 3 then some p.2.2.2 else none)))
    exact h1.trans h2
  simp only [dfz7Cert, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmain
  rw [hval_eq 1 (by omega), hval_eq 2 (by omega), hval_eq 3 (by omega), hval_eq 4 (by omega),
      hval_eq 5 (by omega), hval_eq 6 (by omega), hval_eq 7 (by omega), hval_eq 9 (by omega),
      hval_eq 10 (by omega), hval_eq 11 (by omega), hval_eq 12 (by omega)] at hmain
  norm_num at hmain; linarith

end Dfz7Proof

end NonShannon

namespace CertChecker

open FinProb NonShannon

def dfz7Tree : PagedLinForm :=
  (((((((((((PagedLinForm.zero.add 1 (-3)).add 2 (-4)).add 3 5).add 4 (-3)).add 5 6).add 6 7).add 7 (-8)).add 9 2).add 10 2).add 11 (-2)).add 12 (-2))

theorem eval_dfz7Tree_nonneg {Ω α β γ δ : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) :
    0 ≤ dfz7Tree.eval (h4 μ a b c d) := by
  have h7 := dfz7_ineq μ a b c d
  unfold dfz7Tree
  repeat rw [PagedLinForm.eval_add _ _ _ _ (by omega)]
  rw [PagedLinForm.eval_zero]
  norm_num; linarith

end CertChecker

end C3aGHR
