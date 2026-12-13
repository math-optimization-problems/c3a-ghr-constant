module

public import SumDiffUpperBound.Submodularity
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic


@[expose] public section

open scoped BigOperators Pointwise Classical
open Finset

namespace C3aGHR

namespace FinProb

section ConditionalCopy

variable {Ω Ω₁ Ω₂ α β γ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

lemma copy_lemma (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ∃ (μ' : FinProb (Ω × Ω)),
      SameLaw μ' (fun ω => (X ω.1, Y ω.1, Z ω.1)) μ (fun ω => (X ω, Y ω, Z ω)) ∧
      SameLaw μ' (fun ω => (X ω.2, Y ω.1)) μ (fun ω => (X ω, Y ω)) ∧
      H μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) + H μ' (fun ω => Y ω.1) =
        H μ' (fun ω => ((X ω.1, Z ω.1), Y ω.1)) + H μ' (fun ω => (X ω.2, Y ω.1)) := by
  let pY : β → ℝ := fun y => mass μ Y y
  let q : Ω × Ω → ℝ := fun ω =>
    if Y ω.1 = Y ω.2 ∧ 0 < pY (Y ω.1) then μ.p ω.1 * μ.p ω.2 / pY (Y ω.1) else 0
  have hq_nonneg : ∀ ω, 0 ≤ q ω := fun ω => by
    dsimp only [q]; split_ifs with h
    · exact div_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _)) (le_of_lt h.2)
    · exact le_rfl
  have hq_row : ∀ ω₁, ∑ ω₂ : Ω, q (ω₁, ω₂) = μ.p ω₁ := fun ω₁ => by
    by_cases hpos : 0 < pY (Y ω₁)
    · have hstep : ∑ ω₂ : Ω, q (ω₁, ω₂) =
          ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Y ω₂ = Y ω₁), μ.p ω₁ * μ.p ω₂ / pY (Y ω₁) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        dsimp only [q]
        by_cases heq : Y ω₁ = Y ω₂
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨heq, hpos⟩ h),
              ite_eq_left_iff.mpr (fun h => absurd heq.symm h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 heq),
              ite_eq_right_iff.mpr (fun h => absurd h.symm heq)]
      rw [hstep]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      have hmass : ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Y ω₂ = Y ω₁), μ.p ω₂ = pY (Y ω₁) := rfl
      rw [hmass, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
    · have hp0 : μ.p ω₁ = 0 := by
        by_contra hne; exact hpos ((mass_pos_iff μ Y (Y ω₁)).mpr ⟨ω₁, rfl, pos_of_ne_zero μ hne⟩)
      rw [hp0]
      exact Finset.sum_eq_zero fun ω₂ _ => by dsimp only [q]; simp [hpos]
  have hq_col : ∀ ω₂, ∑ ω₁ : Ω, q (ω₁, ω₂) = μ.p ω₂ := fun ω₂ => by
    have hsym : ∀ ω₁, q (ω₁, ω₂) = q (ω₂, ω₁) := fun ω₁ => by
      dsimp only [q]; by_cases heq : Y ω₁ = Y ω₂
      · simp [heq, mul_comm]
      · have hne : Y ω₂ ≠ Y ω₁ := fun h => heq h.symm
        simp [heq, hne]
    simp_rw [hsym]; exact hq_row ω₂
  let μ' : FinProb (Ω × Ω) := {
    p := q
    nonneg := hq_nonneg
    sum_eq_one := by rw [Fintype.sum_prod_type]; simp_rw [hq_row]; exact μ.sum_eq_one
  }
  have hlaw1 : SameLaw μ' (fun ω => (X ω.1, Y ω.1, Z ω.1)) μ (fun ω => (X ω, Y ω, Z ω)) := fun v => by
    rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    by_cases h1 : (X ω₁, Y ω₁, Z ω₁) = v
    · simp [μ', h1, hq_row ω₁]
    · simp [h1]
  have hlaw2 : SameLaw μ' (fun ω => (X ω.2, Y ω.1)) μ (fun ω => (X ω, Y ω)) := fun ⟨x, y⟩ => by
    rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have hpt : ∀ ω₁ : Ω,
        (if (X ω₂, Y ω₁) = (x, y) then μ'.p (ω₁, ω₂) else 0) =
        (if (X ω₂, Y ω₂) = (x, y) then μ'.p (ω₁, ω₂) else 0) := fun ω₁ => by
      by_cases hy12 : Y ω₁ = Y ω₂
      · simp [hy12]
      · have hq0 : μ'.p (ω₁, ω₂) = 0 := by
          dsimp only [μ', q]; exact ite_eq_right_iff.mpr fun h => absurd h.1 hy12
        simp [hq0]
    trans ∑ ω₁ : Ω, if (X ω₂, Y ω₂) = (x, y) then μ'.p (ω₁, ω₂) else 0
    · exact Finset.sum_congr rfl fun ω₁ _ => by convert hpt ω₁
    · by_cases h2 : (X ω₂, Y ω₂) = (x, y)
      · simp [μ', h2, hq_col ω₂]
      · simp [h2]
  have hfact : ∀ (u : α × γ) (x : α) (y : β),
      mass μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) (u, (x, y)) =
        if pY y = 0 then 0 else
          mass μ (fun ω => ((X ω, Z ω), Y ω)) (u, y) * mass μ (fun ω => (X ω, Y ω)) (x, y) / pY y := by
    intro u x y
    rw [mass_eq_sum_ite, mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type]
    by_cases hpy0 : pY y = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpy0 h)]
      refine Finset.sum_eq_zero fun ω₁ _ => Finset.sum_eq_zero fun ω₂ _ => ?_
      split_ifs with h
      · have hy1 : Y ω₁ = y := congrArg (fun t => t.2.2) h
        dsimp only [μ', q]; split_ifs with hq
        · linarith [hy1 ▸ hq.2]
        · rfl
      · rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpy0)]
      have hpy_pos : 0 < pY y := lt_of_le_of_ne (mass_nonneg μ Y y) (Ne.symm hpy0)
      rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω₂ _ => ?_
      split_ifs with hEq h1 h2 h2 h1' h2'
      · have hy1 : Y ω₁ = y := (Prod.mk.inj h1).2
        have hy2 : Y ω₂ = y := (Prod.mk.inj h2).2
        dsimp only [μ', q]
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hy1.trans hy2.symm, hy1 ▸ hpy_pos⟩ h),
            hy1, div_eq_mul_inv]
      · simp only [mul_zero, zero_mul]
        have hy1 : Y ω₁ = y := (Prod.mk.inj h1).2
        have hx2 : X ω₂ = x := (Prod.mk.inj (Prod.mk.inj hEq).2).1
        dsimp only [μ', q]; split_ifs with hq
        · exact absurd (Prod.ext hx2 (hq.1.symm.trans hy1)) h2
        · rfl
      · exact absurd (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).2) h1
      · exact absurd (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).2) h1
      · exact absurd (Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h2').1 (Prod.mk.inj h1').2)) hEq
      · simp
      · simp
      · simp
  have hlaw_u : SameLaw μ' (fun ω => ((X ω.1, Z ω.1), Y ω.1)) μ (fun ω => ((X ω, Z ω), Y ω)) :=
    sameLaw_comp hlaw1 (fun t => ((t.1, t.2.2), t.2.1))
  have hlaw_y : SameLaw μ' (fun ω => Y ω.1) μ Y := sameLaw_comp hlaw1 (fun t => t.2.1)
  have hci : H μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) + H μ' (fun ω => Y ω.1) =
      H μ' (fun ω => ((X ω.1, Z ω.1), Y ω.1)) + H μ' (fun ω => (X ω.2, Y ω.1)) := by
    rw [H_eq_of_same_law hlaw_y, H_eq_of_same_law hlaw_u, H_eq_of_same_law hlaw2]
    let SU := Finset.univ.image (fun ω => (X ω, Z ω))
    let SX := Finset.univ.image X
    let SY := Finset.univ.image Y
    let pU : α × γ → β → ℝ := fun u y => mass μ (fun ω => ((X ω, Z ω), Y ω)) (u, y)
    let pX : α → β → ℝ := fun x y => mass μ (fun ω => (X ω, Y ω)) (x, y)
    have hpU_nn : ∀ u y, 0 ≤ pU u y := fun u y => mass_nonneg _ _ _
    have hpX_nn : ∀ x y, 0 ≤ pX x y := fun x y => mass_nonneg _ _ _
    have hsumU : ∀ y, ∑ u ∈ SU, pU u y = pY y := fun y => by
      dsimp only [SU, pU, pY]; convert (mass_snd_eq_sum μ (fun ω => (X ω, Z ω)) Y y).symm
    have hsumX : ∀ y, ∑ x ∈ SX, pX x y = pY y := fun y => by
      dsimp only [SX, pX, pY]; convert (mass_snd_eq_sum μ X Y y).symm
    have hLHS : H μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) =
        ∑ y ∈ SY, ∑ u ∈ SU, ∑ x ∈ SX,
          Real.negMulLog (if pY y = 0 then 0 else pU u y * pX x y / pY y) := by
      rw [H_eq_sum_of_superset _ _ (SU ×ˢ (SX ×ˢ SY)) fun ω _ =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩,
        Finset.sum_product]
      simp_rw [Finset.sum_product]
      calc ∑ u ∈ SU, ∑ x ∈ SX, ∑ y ∈ SY,
            Real.negMulLog (mass μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) (u, (x, y)))
          = ∑ u ∈ SU, ∑ y ∈ SY, ∑ x ∈ SX,
              Real.negMulLog (mass μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) (u, (x, y))) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ y ∈ SY, ∑ u ∈ SU, ∑ x ∈ SX,
              Real.negMulLog (if pY y = 0 then 0 else pU u y * pX x y / pY y) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun x _ => by rw [hfact u x y]
    have hHU : H μ (fun ω => ((X ω, Z ω), Y ω)) = ∑ y ∈ SY, ∑ u ∈ SU, Real.negMulLog (pU u y) := by
      rw [H_eq_sum_of_superset _ _ (SU ×ˢ SY) fun ω _ =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        Finset.sum_product, Finset.sum_comm]
    have hHX : H μ (fun ω => (X ω, Y ω)) = ∑ y ∈ SY, ∑ x ∈ SX, Real.negMulLog (pX x y) := by
      rw [H_eq_sum_of_superset _ _ (SX ×ˢ SY) fun ω _ =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        Finset.sum_product, Finset.sum_comm]
    have hHY : H μ Y = ∑ y ∈ SY, Real.negMulLog (pY y) :=
      H_eq_sum_of_superset _ _ SY fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hLHS, hHY, hHU, hHX, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy0 : pY y = 0
    · have hSU0 : ∑ u ∈ SU, Real.negMulLog (pU u y) = 0 := Finset.sum_eq_zero fun u hu => by
        have hle := Finset.single_le_sum (fun u' _ => hpU_nn u' y) hu
        rw [le_antisymm (by rw [← hy0, ← hsumU y]; exact hle) (hpU_nn u y), Real.negMulLog_zero]
      have hSX0 : ∑ x ∈ SX, Real.negMulLog (pX x y) = 0 := Finset.sum_eq_zero fun x hx => by
        have hle := Finset.single_le_sum (fun x' _ => hpX_nn x' y) hx
        rw [le_antisymm (by rw [← hy0, ← hsumX y]; exact hle) (hpX_nn x y), Real.negMulLog_zero]
      simp [hy0, hSU0, hSX0]
    · simp only [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
      have hpy_pos : 0 < pY y := lt_of_le_of_ne (mass_nonneg μ Y y) (Ne.symm hy0)
      have hterm : ∀ u ∈ SU, ∀ x ∈ SX,
          Real.negMulLog (pU u y * pX x y / pY y) =
          (pX x y / pY y) * Real.negMulLog (pU u y) +
          (pU u y / pY y) * Real.negMulLog (pX x y) -
          (pU u y * pX x y / pY y) * (-Real.log (pY y)) := fun u _ x _ => by
        rcases eq_or_lt_of_le (hpU_nn u y) with hu0 | hu_pos
        · rw [← hu0]; simp
        · rcases eq_or_lt_of_le (hpX_nn x y) with hx0 | hx_pos
          · rw [← hx0]; simp
          · rw [Real.negMulLog, Real.negMulLog, Real.negMulLog,
              Real.log_div (ne_of_gt (mul_pos hu_pos hx_pos)) (ne_of_gt hpy_pos),
              Real.log_mul (ne_of_gt hu_pos) (ne_of_gt hx_pos)]
            ring
      have hmain : ∑ u ∈ SU, ∑ x ∈ SX, Real.negMulLog (pU u y * pX x y / pY y) =
          (∑ u ∈ SU, Real.negMulLog (pU u y)) + (∑ x ∈ SX, Real.negMulLog (pX x y)) -
          Real.negMulLog (pY y) := by
        calc ∑ u ∈ SU, ∑ x ∈ SX, Real.negMulLog (pU u y * pX x y / pY y)
            = ∑ u ∈ SU, ∑ x ∈ SX,
                ((pX x y / pY y) * Real.negMulLog (pU u y) +
                 (pU u y / pY y) * Real.negMulLog (pX x y) -
                 (pU u y * pX x y / pY y) * (-Real.log (pY y))) :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun x hx => hterm u hu x hx
          _ = (∑ u ∈ SU, ∑ x ∈ SX, (pX x y / pY y) * Real.negMulLog (pU u y)) +
              (∑ u ∈ SU, ∑ x ∈ SX, (pU u y / pY y) * Real.negMulLog (pX x y)) -
              (∑ u ∈ SU, ∑ x ∈ SX, (pU u y * pX x y / pY y) * (-Real.log (pY y))) := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = (∑ u ∈ SU, Real.negMulLog (pU u y)) + (∑ x ∈ SX, Real.negMulLog (pX x y)) -
              Real.negMulLog (pY y) := by
              congr 1
              · congr 1
                · refine Finset.sum_congr rfl fun u _ => ?_
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
                  rw [hsumX y, mul_inv_cancel₀ hy0, one_mul]
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
                  rw [hsumU y, mul_inv_cancel₀ hy0, one_mul]
              · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
                rw [hsumX y, ← Finset.sum_mul, hsumU y]
                calc pY y * pY y * (pY y)⁻¹ * -Real.log (pY y)
                    = pY y * (pY y * (pY y)⁻¹) * -Real.log (pY y) := by ring
                  _ = Real.negMulLog (pY y) := by
                    rw [mul_inv_cancel₀ hy0, mul_one, Real.negMulLog]; ring
      linarith
  exact ⟨μ', hlaw1, hlaw2, hci⟩

section RuzsaCoupling

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma coupling_exists (X Y : Finset G) :
    ∃ Γ : Finset (G × G),
      Γ ⊆ X ×ˢ Y ∧ Γ.card = (X - Y).card ∧
      ∀ p₁ ∈ Γ, ∀ p₂ ∈ Γ, p₁.1 - p₁.2 = p₂.1 - p₂.2 → p₁ = p₂ := by
  have hrep : ∀ z ∈ X - Y, ∃ p ∈ X ×ˢ Y, p.1 - p.2 = z := fun z hz => by
    rcases Finset.mem_sub.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  let pick : G → G × G := fun z =>
    if h : ∃ p ∈ X ×ˢ Y, p.1 - p.2 = z then Classical.choose h else (0, 0)
  have hpick : ∀ z ∈ X - Y, pick z ∈ X ×ˢ Y ∧ (pick z).1 - (pick z).2 = z := fun z hz => by
    have hex := hrep z hz; dsimp only [pick]; split_ifs; exact Classical.choose_spec hex
  let Γ := (X - Y).image pick
  refine ⟨Γ, ?_, Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq => ?_, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hpick z hz).1
  · rw [← (hpick z₁ hz₁).2, ← (hpick z₂ hz₂).2, heq]
  · intro p₁ hp₁ p₂ hp₂ hdiff
    rcases Finset.mem_image.mp hp₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨z₂, hz₂, rfl⟩
    have hz : z₁ = z₂ := by rw [← (hpick z₁ hz₁).2, ← (hpick z₂ hz₂).2, hdiff]
    rw [hz]

omit [DecidableEq G] in
lemma coupled_ruzsa_link (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂)
    (X Y : Ω₁ → G) (W : Ω₂ → G)
    (hdi : ∀ ω₁ ω₂, 0 < μ₁.p ω₁ → 0 < μ₁.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ →
      X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂) :
    H μ₁ (fun ω => (X ω, Y ω)) + H μ₂ W ≤
      H (μ₁.prod μ₂) (fun ω => X ω.1 + W ω.2) + H (μ₁.prod μ₂) (fun ω => Y ω.1 + W ω.2) := by
  let μ := μ₁.prod μ₂
  have hpart : H μ (fun ω => ((X ω.1, Y ω.1), W ω.2)) =
      H μ (fun ω => (X ω.1 + W ω.2, Y ω.1 + W ω.2)) := by
    apply H_eq_of_same_partition; intro ω₁ ω₂ h1 h2
    have h1a := (pos_of_prod_pos μ₁ μ₂ h1).1
    have h2a := (pos_of_prod_pos μ₁ μ₂ h2).1
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hw⟩; exact ⟨by rw [hx, hw], by rw [hy, hw]⟩
    · rintro ⟨hxw, hyw⟩
      have hdiff : X ω₁.1 - Y ω₁.1 = X ω₂.1 - Y ω₂.1 := by
        calc X ω₁.1 - Y ω₁.1 = (X ω₁.1 + W ω₁.2) - (Y ω₁.1 + W ω₁.2) := by abel
          _ = (X ω₂.1 + W ω₂.2) - (Y ω₂.1 + W ω₂.2) := by rw [hxw, hyw]
          _ = X ω₂.1 - Y ω₂.1 := by abel
      obtain ⟨hx, hy⟩ := hdi ω₁.1 ω₂.1 h1a h2a hdiff
      exact ⟨⟨hx, hy⟩, add_left_cancel (hx ▸ hxw)⟩
  have hsub := H_pair_le_add μ (fun ω => X ω.1 + W ω.2) (fun ω => Y ω.1 + W ω.2)
  have hprod := H_prod μ₁ μ₂ (fun ω => (X ω, Y ω)) W
  linarith

end RuzsaCoupling

end ConditionalCopy

end FinProb

end C3aGHR
