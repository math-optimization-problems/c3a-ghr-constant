module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card


@[expose] public section

open scoped BigOperators Classical
open Finset

namespace C3aGHR

structure FinProb (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

namespace FinProb

variable {Ω Ω₁ Ω₂ α β : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

lemma pos_of_ne_zero (μ : FinProb Ω) {ω : Ω} (hne : μ.p ω ≠ 0) : 0 < μ.p ω :=
  lt_of_le_of_ne (μ.nonneg ω) hne.symm

lemma pos_of_prod_pos (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) {ω : Ω₁ × Ω₂}
    (hω : 0 < μ₁.p ω.1 * μ₂.p ω.2) : 0 < μ₁.p ω.1 ∧ 0 < μ₂.p ω.2 := by
  have h1 : 0 < μ₁.p ω.1 := by
    by_contra hle; push Not at hle
    have hz : μ₁.p ω.1 = 0 := le_antisymm hle (μ₁.nonneg _)
    rw [hz, zero_mul] at hω; exact lt_irrefl 0 hω
  have h2 : 0 < μ₂.p ω.2 := by
    by_contra hle; push Not at hle
    have hz : μ₂.p ω.2 = 0 := le_antisymm hle (μ₂.nonneg _)
    rw [hz, mul_zero] at hω; exact lt_irrefl 0 hω
  exact ⟨h1, h2⟩

noncomputable def mass (μ : FinProb Ω) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω

noncomputable def H (μ : FinProb Ω) (X : Ω → α) : ℝ :=
  ∑ a ∈ Finset.univ.image X, Real.negMulLog (mass μ X a)

def SameLaw (μ₁ : FinProb Ω₁) (X₁ : Ω₁ → α) (μ₂ : FinProb Ω₂) (X₂ : Ω₂ → α) : Prop :=
  ∀ a : α, mass μ₁ X₁ a = mass μ₂ X₂ a

lemma mass_eq_sum_ite (μ : FinProb Ω) (X : Ω → α) (a : α) :
    mass μ X a = ∑ ω : Ω, if X ω = a then μ.p ω else 0 :=
  Finset.sum_filter _ _

lemma mass_nonneg (μ : FinProb Ω) (X : Ω → α) (a : α) : 0 ≤ mass μ X a :=
  Finset.sum_nonneg fun ω _ => μ.nonneg ω

lemma mass_eq_zero_of_forall (μ : FinProb Ω) (X : Ω → α) (a : α)
    (h : ∀ ω, X ω = a → μ.p ω = 0) : mass μ X a = 0 :=
  Finset.sum_eq_zero fun ω hω => h ω (Finset.mem_filter.mp hω).2

lemma mass_pos_iff (μ : FinProb Ω) (X : Ω → α) (a : α) :
    0 < mass μ X a ↔ ∃ ω, X ω = a ∧ 0 < μ.p ω := by
  constructor
  · intro hpos
    by_contra hno; push Not at hno
    have hz := mass_eq_zero_of_forall μ X a fun ω hω => le_antisymm (hno ω hω) (μ.nonneg ω)
    linarith
  · rintro ⟨ω, rfl, hω⟩
    have hle : μ.p ω ≤ mass μ X (X ω) :=
      Finset.single_le_sum (fun ω' _ => μ.nonneg ω') (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)
    exact lt_of_lt_of_le hω hle

lemma mass_le_one (μ : FinProb Ω) (X : Ω → α) (a : α) : mass μ X a ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg fun ω => μ.nonneg ω).trans μ.sum_eq_one.le

lemma sum_mass_eq_sum_filter (μ : FinProb Ω) (X : Ω → α) (S : Finset α) :
    ∑ a ∈ S, mass μ X a = ∑ ω ∈ Finset.univ.filter (fun ω => X ω ∈ S), μ.p ω := by
  unfold mass
  have h1 : ∀ a ∈ S,
      ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω =
      ∑ ω ∈ (Finset.univ.filter (fun ω => X ω ∈ S)).filter (fun ω => X ω = a), μ.p ω := by
    intro a ha
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ ha, h⟩, And.right⟩
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (fun ω hω => (Finset.mem_filter.mp hω).2) _

lemma sum_mass_eq_one_of_superset (μ : FinProb Ω) (X : Ω → α) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) : ∑ a ∈ S, mass μ X a = 1 := by
  rw [sum_mass_eq_sum_filter]
  have hsub : ∑ ω ∈ Finset.univ.filter (fun ω => X ω ∈ S), μ.p ω = ∑ ω : Ω, μ.p ω := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hnot => ?_
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hS ω (pos_of_ne_zero μ hne)⟩)
  exact hsub.trans μ.sum_eq_one

lemma H_eq_sum_of_superset (μ : FinProb Ω) (X : Ω → α) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) :
    H μ X = ∑ a ∈ S, Real.negMulLog (mass μ X a) := by
  let U : Finset α := S ∪ Finset.univ.image X
  have hL : H μ X = ∑ a ∈ U, Real.negMulLog (mass μ X a) := by
    refine Finset.sum_subset Finset.subset_union_right fun a _ hnot => ?_
    have hz := mass_eq_zero_of_forall μ X a fun ω hω =>
      False.elim (hnot (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, hω⟩))
    rw [hz, Real.negMulLog_zero]
  have hR : ∑ a ∈ S, Real.negMulLog (mass μ X a) = ∑ a ∈ U, Real.negMulLog (mass μ X a) := by
    refine Finset.sum_subset Finset.subset_union_left fun a _ hnot => ?_
    have hz := mass_eq_zero_of_forall μ X a fun ω hω => by
      by_contra hne; exact hnot (hω ▸ hS ω (pos_of_ne_zero μ hne))
    rw [hz, Real.negMulLog_zero]
  exact hL.trans hR.symm

lemma H_nonneg (μ : FinProb Ω) (X : Ω → α) : 0 ≤ H μ X :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (mass_nonneg μ X a) (mass_le_one μ X a)

lemma H_eq_of_same_law {μ₁ : FinProb Ω₁} {X₁ : Ω₁ → α} {μ₂ : FinProb Ω₂} {X₂ : Ω₂ → α}
    (h : SameLaw μ₁ X₁ μ₂ X₂) : H μ₁ X₁ = H μ₂ X₂ := by
  let S : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  have h1 := H_eq_sum_of_superset μ₁ X₁ S fun ω _ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem X₁ (Finset.mem_univ ω))
  have h2 := H_eq_sum_of_superset μ₂ X₂ S fun ω _ =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem X₂ (Finset.mem_univ ω))
  rw [h1, h2]
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

lemma H_const (μ : FinProb Ω) (c : α) : H μ (fun _ => c) = 0 := by
  rw [H_eq_sum_of_superset μ (fun _ => c) {c} (fun _ _ => Finset.mem_singleton_self c),
      Finset.sum_singleton]
  have hm : mass μ (fun _ => c) c = 1 := by
    simpa using sum_mass_eq_one_of_superset μ (fun _ => c) {c} (fun _ _ => Finset.mem_singleton_self c)
  rw [hm, Real.negMulLog_one]

lemma mass_comp_eq_sum (μ : FinProb Ω) (X : Ω → α) (f : α → β) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) (b : β) :
    mass μ (f ∘ X) b = ∑ a ∈ S.filter (fun a => f a = b), mass μ X a := by
  rw [sum_mass_eq_sum_filter]; unfold mass
  refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
  · intro ω hω; exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hω).2).2⟩
  · intro ω hω
    rcases Finset.mem_sdiff.mp hω with ⟨h1, h2⟩
    by_contra hne
    exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω,
      Finset.mem_filter.mpr ⟨hS ω (pos_of_ne_zero μ hne), (Finset.mem_filter.mp h1).2⟩⟩)

lemma sameLaw_comp {μ₁ : FinProb Ω₁} {X₁ : Ω₁ → α} {μ₂ : FinProb Ω₂} {X₂ : Ω₂ → α}
    (h : SameLaw μ₁ X₁ μ₂ X₂) (f : α → β) : SameLaw μ₁ (f ∘ X₁) μ₂ (f ∘ X₂) := by
  intro b
  let S : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  rw [mass_comp_eq_sum μ₁ X₁ f S (fun ω _ =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))) b,
    mass_comp_eq_sum μ₂ X₂ f S (fun ω _ =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))) b]
  exact Finset.sum_congr rfl fun a _ => h a

lemma H_comp_le (μ : FinProb Ω) (X : Ω → α) (f : α → β) : H μ (f ∘ X) ≤ H μ X := by
  let SA : Finset α := Finset.univ.image X
  let SB : Finset β := SA.image f
  rw [H_eq_sum_of_superset μ (f ∘ X) SB fun ω _ =>
      Finset.mem_image_of_mem f (Finset.mem_image_of_mem X (Finset.mem_univ ω)),
    H_eq_sum_of_superset μ X SA fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω),
    ← Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem f ha) _]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mass_comp_eq_sum μ X f SA (fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω)) b]
  set mB : ℝ := ∑ a ∈ SA.filter (fun a => f a = b), mass μ X a
  have hmB : Real.negMulLog mB = ∑ a ∈ SA.filter (fun a => f a = b), (-mass μ X a * Real.log mB) := by
    rw [Real.negMulLog, show mB = ∑ a ∈ SA.filter (fun a => f a = b), mass μ X a from rfl,
      ← Finset.sum_neg_distrib, Finset.sum_mul]
  rw [hmB]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Real.negMulLog]
  rcases eq_or_lt_of_le (mass_nonneg μ X a) with h0 | hpos
  · rw [← h0]; simp
  · have hle := Finset.single_le_sum (fun a' _ => mass_nonneg μ X a') ha
    have hlog := Real.log_le_log hpos hle
    nlinarith

private lemma H_le_of_determines (μ : FinProb Ω) (U : Ω → α) (V : Ω → β)
    (hUV : ∀ ω₁ ω₂, 0 < μ.p ω₁ → 0 < μ.p ω₂ → U ω₁ = U ω₂ → V ω₁ = V ω₂) :
    H μ V ≤ H μ U := by
  by_cases hne : ∃ ω₀, 0 < μ.p ω₀
  · obtain ⟨ω₀, _⟩ := hne
    let f : α → β := fun u =>
      if h : ∃ ω, 0 < μ.p ω ∧ U ω = u then V (Classical.choose h) else V ω₀
    have hfU : ∀ ω, 0 < μ.p ω → f (U ω) = V ω := fun ω hpos => by
      have hex : ∃ ω', 0 < μ.p ω' ∧ U ω' = U ω := ⟨ω, hpos, rfl⟩
      have hsp := Classical.choose_spec hex
      change (if h : ∃ ω', 0 < μ.p ω' ∧ U ω' = U ω then V (Classical.choose h) else V ω₀) = V ω
      split_ifs
      exact hUV _ _ hsp.1 hpos hsp.2
    have hsame : SameLaw μ V μ (f ∘ U) := fun v => by
      unfold mass
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
      · intro ω hω hnot; by_contra hne0
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, by
          change f (U ω) = v; rw [hfU ω (pos_of_ne_zero μ hne0), (Finset.mem_filter.mp hω).2]⟩)
      · intro ω hω hnot; by_contra hne0
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω,
          (hfU ω (pos_of_ne_zero μ hne0)) ▸ (Finset.mem_filter.mp hω).2⟩)
    rw [H_eq_of_same_law hsame]
    exact H_comp_le μ U f
  · push Not at hne
    have hz : ∑ ω : Ω, μ.p ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hne ω) (μ.nonneg ω)
    linarith [μ.sum_eq_one]

lemma H_eq_of_same_partition (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (hpart : ∀ ω₁ ω₂, 0 < μ.p ω₁ → 0 < μ.p ω₂ → (X ω₁ = X ω₂ ↔ Y ω₁ = Y ω₂)) :
    H μ X = H μ Y :=
  le_antisymm
    (H_le_of_determines μ Y X fun ω₁ ω₂ h1 h2 => (hpart ω₁ ω₂ h1 h2).mpr)
    (H_le_of_determines μ X Y fun ω₁ ω₂ h1 h2 => (hpart ω₁ ω₂ h1 h2).mp)

lemma H_le_log_card (μ : FinProb Ω) (X : Ω → α) (S : Finset α) (hS : S.Nonempty)
    (hsupp : ∀ ω, 0 < μ.p ω → X ω ∈ S) : H μ X ≤ Real.log (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum1 := sum_mass_eq_one_of_superset μ X S hsupp
  rw [H_eq_sum_of_superset μ X S hsupp]
  have hdiff : ∑ a ∈ S, Real.negMulLog (mass μ X a) - Real.log (S.card : ℝ) ≤ 0 := by
    have hlog_sum : Real.log (S.card : ℝ) = ∑ a ∈ S, mass μ X a * Real.log (S.card : ℝ) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    rw [hlog_sum, ← Finset.sum_sub_distrib]
    calc ∑ a ∈ S, (Real.negMulLog (mass μ X a) - mass μ X a * Real.log (S.card : ℝ))
        ≤ ∑ a ∈ S, (1 / (S.card : ℝ) - mass μ X a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          let m : ℝ := mass μ X a
          rcases eq_or_lt_of_le (mass_nonneg μ X a) with hm0 | hm_pos
          · rw [← hm0, Real.negMulLog_zero, zero_mul, sub_zero, sub_zero]; positivity
          · have hgibbs := mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ((S.card : ℝ) * m)))
              (le_of_lt hm_pos)
            have hlhs : m * Real.log (1 / ((S.card : ℝ) * m)) =
                Real.negMulLog m - m * Real.log (S.card : ℝ) := by
              rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hSpos) (ne_of_gt hm_pos),
                Real.negMulLog]; ring
            have hrhs : m * (1 / ((S.card : ℝ) * m) - 1) = 1 / (S.card : ℝ) - m := by
              rw [mul_sub, mul_one, mul_one_div, mul_comm (S.card : ℝ) m,
                div_mul_eq_div_div, div_self (ne_of_gt hm_pos)]
            rwa [hlhs, hrhs] at hgibbs
      _ = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum1,
            mul_one_div_cancel (ne_of_gt hSpos), sub_self]
  linarith

noncomputable def unif (S : Finset α) (hS : S.Nonempty) : FinProb S where
  p _ := 1 / (S.card : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp [ne_of_gt hpos]

lemma H_unif (S : Finset α) (hS : S.Nonempty) :
    H (unif S hS) (Subtype.val : S → α) = Real.log (S.card : ℝ) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [H_eq_sum_of_superset (unif S hS) Subtype.val S (fun ω _ => ω.2)]
  have hmass : ∀ a ∈ S, mass (unif S hS) Subtype.val a = 1 / (S.card : ℝ) := fun a ha => by
    unfold mass unif
    have hf : Finset.univ.filter (fun ω : S => (ω : α) = a) = {⟨a, ha⟩} := by
      ext ω; simp [Subtype.ext_iff]
    rw [hf, Finset.sum_singleton]
  calc ∑ a ∈ S, Real.negMulLog (mass (unif S hS) Subtype.val a)
      = ∑ _a ∈ S, Real.negMulLog (1 / (S.card : ℝ)) :=
        Finset.sum_congr rfl fun a ha => by rw [hmass a ha]
    _ = Real.log (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.negMulLog, one_div, Real.log_inv]
        field_simp [ne_of_gt hpos]

noncomputable def prod (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) : FinProb (Ω₁ × Ω₂) where
  p ω := μ₁.p ω.1 * μ₂.p ω.2
  nonneg ω := mul_nonneg (μ₁.nonneg ω.1) (μ₂.nonneg ω.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, μ₂.sum_eq_one, mul_one, μ₁.sum_eq_one]

lemma mass_prod (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (X : Ω₁ → α) (Y : Ω₂ → β) (a : α) (b : β) :
    mass (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) (a, b) = mass μ₁ X a * mass μ₂ Y b := by
  rw [mass_eq_sum_ite, mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h1 : X ω₁ = a <;> by_cases h2 : Y ω₂ = b <;> simp [prod, h1, h2]

lemma sameLaw_prod_fst (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (X : Ω₁ → α) :
    SameLaw (μ₁.prod μ₂) (fun ω => X ω.1) μ₁ X := fun a => by
  rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  by_cases h1 : X ω₁ = a
  · simp [prod, h1, ← Finset.mul_sum, μ₂.sum_eq_one]
  · simp [h1]

lemma sameLaw_prod_snd (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (Y : Ω₂ → β) :
    SameLaw (μ₁.prod μ₂) (fun ω => Y ω.2) μ₂ Y := fun b => by
  rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h2 : Y ω₂ = b
  · simp [prod, h2, ← Finset.sum_mul, μ₁.sum_eq_one]
  · simp [h2]

end FinProb

end C3aGHR
