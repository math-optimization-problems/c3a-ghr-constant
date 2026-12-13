module

public import SumDiffUpperBound.EntropyAndTransfer
public import SumDiffUpperBound.CutSoundness


@[expose] public section

open scoped Classical Pointwise

namespace C3aGHR

namespace CertChecker

open FinProb NonShannon

lemma hConv_add_XY_helper {G Ω₁ Ω_U : Type u} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (i j : Nat) (hlaw : SameLaw μ_U U (convProb ν i j) (convSum X Y i j)) :
    H ((ν.prod ν).prod μ_U) (fun ω => X ω.1.1 + U ω.2) = hConv ν X Y (i + 1) j ∧
    H ((ν.prod ν).prod μ_U) (fun ω => Y ω.1.1 + U ω.2) = hConv ν X Y i (j + 1) ∧
    H ((ν.prod ν).prod μ_U) (fun ω => X ω.1.1 + X ω.1.2 + U ω.2) = hConv ν X Y (i + 2) j ∧
    H ((ν.prod ν).prod μ_U) (fun ω => X ω.1.1 + Y ω.1.2 + U ω.2) = hConv ν X Y (i + 1) (j + 1) ∧
    H ((ν.prod ν).prod μ_U) (fun ω => Y ω.1.1 + Y ω.1.2 + U ω.2) = hConv ν X Y i (j + 2) := by
  have h1 : ∀ (Z : Ω₁ → G) (μ_W : FinProb Ω_U) (W : Ω_U → G),
      SameLaw ((ν.prod ν).prod μ_W) (fun ω => Z ω.1.1 + W ω.2)
        (μ_W.prod ν) (fun p => W p.1 + Z p.2) := by
    intro Z μ_W W v
    have hproj : SameLaw ((ν.prod ν).prod μ_W) (fun ω => (W ω.2, Z ω.1.1))
        (μ_W.prod ν) (fun p => (W p.1, Z p.2)) := by
      intro ⟨w, z⟩
      have hcomm : SameLaw ((ν.prod ν).prod μ_W) (fun ω => (W ω.2, Z ω.1.1))
          (μ_W.prod (ν.prod ν)) (fun q => (W q.1, Z q.2.1)) := by
        let e : (Ω₁ × Ω₁) × Ω_U ≃ Ω_U × (Ω₁ × Ω₁) := Equiv.prodComm _ _
        intro u; unfold mass
        refine Finset.sum_equiv e (fun _ => by simp [Finset.mem_filter, e, Equiv.prodComm_apply])
          (fun ω _ => by show ν.p ω.1.1 * ν.p ω.1.2 * μ_W.p ω.2 = μ_W.p ω.2 * (ν.p ω.1.1 * ν.p ω.1.2); ring)
      rw [hcomm (w, z), mass_prod μ_W (ν.prod ν) W (fun p => Z p.1), mass_prod, sameLaw_prod_fst ν ν Z z]
    have hcomp := sameLaw_comp hproj (fun p => p.1 + p.2) v
    rw [show (fun ω : (Ω₁ × Ω₁) × Ω_U => Z ω.1.1 + W ω.2) = (fun ω => W ω.2 + Z ω.1.1) from
      funext fun _ => add_comm _ _]
    exact hcomp
  have hlift : ∀ (Z : Ω₁ → G) {Ω_A Ω_B : Type u} [Fintype Ω_A] [Fintype Ω_B]
      (μ_A : FinProb Ω_A) (A : Ω_A → G) (μ_B : FinProb Ω_B) (B : Ω_B → G),
      SameLaw μ_A A μ_B B →
      SameLaw (μ_A.prod ν) (fun p => A p.1 + Z p.2) (μ_B.prod ν) (fun p => B p.1 + Z p.2) := by
    intro Z _ _ _ _ μ_A A μ_B B hAB
    have hpair : SameLaw (μ_A.prod ν) (fun p => (A p.1, Z p.2))
        (μ_B.prod ν) (fun p => (B p.1, Z p.2)) := fun ⟨a, z⟩ => by rw [mass_prod, mass_prod, hAB a]
    exact sameLaw_comp hpair (fun p => p.1 + p.2)
  have h2 : ∀ (Z₁ Z₂ : Ω₁ → G),
      SameLaw ((ν.prod ν).prod μ_U) (fun ω => Z₁ ω.1.1 + Z₂ ω.1.2 + U ω.2)
        ((μ_U.prod ν).prod ν) (fun q => (U q.1.1 + Z₁ q.1.2) + Z₂ q.2) := by
    intro Z₁ Z₂ v
    let e : (Ω₁ × Ω₁) × Ω_U ≃ (Ω_U × Ω₁) × Ω₁ :=
      { toFun := fun ω => ((ω.2, ω.1.1), ω.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    unfold mass
    refine Finset.sum_equiv e (fun ω => ?_) (fun ω _ => by
      show ν.p ω.1.1 * ν.p ω.1.2 * μ_U.p ω.2 = μ_U.p ω.2 * ν.p ω.1.1 * ν.p ω.1.2; ring)
    have hadd : Z₁ ω.1.1 + Z₂ ω.1.2 + U ω.2 = U ω.2 + Z₁ ω.1.1 + Z₂ ω.1.2 := by abel
    simp [Finset.mem_filter, e, hadd]
  have hstepX : SameLaw (μ_U.prod ν) (fun p => U p.1 + X p.2)
      (convProb ν (i + 1) j) (convSum X Y (i + 1) j) := fun v =>
    (hlift X μ_U U (convProb ν i j) (convSum X Y i j) hlaw v).trans (convSum_add_X_law ν X Y i j v)
  have hstepY : SameLaw (μ_U.prod ν) (fun p => U p.1 + Y p.2)
      (convProb ν i (j + 1)) (convSum X Y i (j + 1)) := fun v =>
    (hlift Y μ_U U (convProb ν i j) (convSum X Y i j) hlaw v).trans (convSum_add_Y_law ν X Y i j v)
  exact ⟨H_eq_of_same_law fun v => (h1 X μ_U U v).trans (hstepX v),
         H_eq_of_same_law fun v => (h1 Y μ_U U v).trans (hstepY v),
         H_eq_of_same_law fun v => ((h2 X X v).trans (hlift X _ _ _ _ hstepX v)).trans (convSum_add_X_law ν X Y (i + 1) j v),
         H_eq_of_same_law fun v => ((h2 X Y v).trans (hlift Y _ _ _ _ hstepX v)).trans (convSum_add_Y_law ν X Y (i + 1) j v),
         H_eq_of_same_law fun v => ((h2 Y Y v).trans (hlift Y _ _ _ _ hstepY v)).trans (convSum_add_Y_law ν X Y i (j + 1) v)⟩

lemma anchorVal_at_conv {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (si sj : Nat) :
    let L := H ν (fun p => (X p, Y p))
    let h := hConv ν X Y
    let av := anchorVal ν (convProb ν si sj) X Y (convSum X Y si sj)
    av 0 = L ∧ av 1 = h 1 0 ∧ av 2 = h 0 1 ∧ av 3 = h 2 0 ∧ av 4 = h 1 1 ∧ av 5 = h 0 2 ∧
    av 6 = h si sj ∧ av 7 = h (si + 1) sj ∧ av 8 = h si (sj + 1) ∧
    av 9 = h (si + 2) sj ∧ av 10 = h (si + 1) (sj + 1) ∧ av 11 = h si (sj + 2) := by
  intro L h av
  let μ_U := convProb ν si sj; let U := convSum X Y si sj; let μ := (ν.prod ν).prod μ_U
  have hU_help := hConv_add_XY_helper ν μ_U X Y U si sj (fun _ => rfl)
  have h0_help := hConv_add_XY_helper ν (convProb ν 0 0) X Y (convSum X Y 0 0) 0 0 (fun _ => rfl)
  have hdropU : ∀ (f : Ω₁ × Ω₁ → G),
      H μ (fun ω => f ω.1) = H ((ν.prod ν).prod (convProb ν 0 0)) (fun ω => f ω.1) := fun f =>
    (H_eq_of_same_law (sameLaw_prod_fst (ν.prod ν) μ_U f)).trans
      (H_eq_of_same_law (sameLaw_prod_fst (ν.prod ν) (convProb ν 0 0) f)).symm
  have hav0 : av 0 = L := by
    have hp : av 0 = H μ (fun ω => (X ω.1.1, Y ω.1.1)) :=
      H_eq_of_same_partition μ _ _ fun _ _ _ _ => by simp [canonicalAnchor, evalSub, evalVec5]
    rw [hp]
    exact H_eq_of_same_law fun v =>
      (sameLaw_prod_fst (ν.prod ν) μ_U (fun q => (X q.1, Y q.1)) v).trans
        (sameLaw_prod_fst ν ν (fun p => (X p, Y p)) v)
  have hav_lo : ∀ k (g : Ω₁ × Ω₁ → G),
      (∀ ω : (Ω₁ × Ω₁) × ConvSpace Ω₁ si sj,
        evalSub (canonicalAnchor k) (X ω.1.1) (Y ω.1.1) (X ω.1.2) (Y ω.1.2) (U ω.2) = [g ω.1]) →
      av k = H ((ν.prod ν).prod (convProb ν 0 0)) (fun ω => g ω.1 + convSum X Y 0 0 ω.2) := by
    intro k g hg
    have hp : av k = H μ (fun ω => g ω.1) := by
      dsimp only [av, anchorVal]
      exact H_eq_of_same_partition μ _ _ fun ω₁ ω₂ _ _ => by rw [hg ω₁, hg ω₂]; simp
    rw [hp, hdropU g, show (fun ω : (Ω₁ × Ω₁) × ConvSpace Ω₁ 0 0 => g ω.1) =
        (fun ω => g ω.1 + convSum X Y 0 0 ω.2) from funext fun ω => by simp [convSum, powSum]]
  have hav_hi : ∀ k (f : (Ω₁ × Ω₁) × ConvSpace Ω₁ si sj → G),
      (∀ ω : (Ω₁ × Ω₁) × ConvSpace Ω₁ si sj,
        evalSub (canonicalAnchor k) (X ω.1.1) (Y ω.1.1) (X ω.1.2) (Y ω.1.2) (U ω.2) = [f ω]) →
      av k = H μ f := fun k f hf => by
    dsimp only [av, anchorVal]
    exact H_eq_of_same_partition μ _ _ fun ω₁ ω₂ _ _ => by rw [hf ω₁, hf ω₂]; simp
  exact ⟨hav0,
    (hav_lo 1 (fun q => X q.1) fun _ => by simp [canonicalAnchor, evalSub, evalVec5]).trans h0_help.1,
    (hav_lo 2 (fun q => Y q.1) fun _ => by simp [canonicalAnchor, evalSub, evalVec5]).trans h0_help.2.1,
    (hav_lo 3 (fun q => X q.1 + X q.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5]).trans h0_help.2.2.1,
    (hav_lo 4 (fun q => X q.1 + Y q.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5]).trans h0_help.2.2.2.1,
    (hav_lo 5 (fun q => Y q.1 + Y q.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5]).trans h0_help.2.2.2.2,
    (hav_hi 6 (fun ω => U ω.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5, U]).trans
      (H_eq_of_same_law (sameLaw_prod_snd (ν.prod ν) μ_U U)),
    (hav_hi 7 (fun ω => X ω.1.1 + U ω.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5, U]).trans hU_help.1,
    (hav_hi 8 (fun ω => Y ω.1.1 + U ω.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5, U]).trans hU_help.2.1,
    (hav_hi 9 (fun ω => X ω.1.1 + X ω.1.2 + U ω.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5, U]).trans hU_help.2.2.1,
    (hav_hi 10 (fun ω => X ω.1.1 + Y ω.1.2 + U ω.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5, U]).trans hU_help.2.2.2.1,
    (hav_hi 11 (fun ω => Y ω.1.1 + Y ω.1.2 + U ω.2) fun _ => by simp [canonicalAnchor, evalSub, evalVec5, U]).trans hU_help.2.2.2.2⟩

lemma eval_addGrid10 (t : PagedLinForm) (f : Nat → ℝ) (hf1 : f 1 = 0)
    (slot : Nat) (v : Int) (hslot : slot < 1024) :
    (addGrid10 t slot v).eval f = t.eval f + (v : ℝ) * f slot := by
  unfold addGrid10
  by_cases h1 : slot = 1
  · subst h1; simp [hf1]
  · have hcond : (slot == 1) = false := by simp [h1]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact t.eval_add slot v f hslot

lemma gridSlot_lt_1024 {i j : Nat} (hi : i < 31) (hj : j < 31) : gridSlot i j < 1024 := by
  unfold gridSlot; split_ifs <;> omega

lemma gridAnchorSlot_lt_1024 {k si sj : Nat} (hk : k < 12) (hsi : si < 29) (hsj : sj < 29) :
    gridAnchorSlot k si sj < 1024 := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [gridAnchorSlot] <;>
  first | omega | exact gridSlot_lt_1024 (by omega) (by omega)

noncomputable def symmConv {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (i j : Nat) : ℝ :=
  (hConv ν X Y i j + hConv ν X Y j i) / 2

lemma conv_grid_props {G : Type u} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (hXY_add : (X + Y).Nonempty) {Γ : Finset (G × G)} (hΓ_ne : Γ.Nonempty)
    (hΓ_sub : Γ ⊆ X ×ˢ Y)
    (hΓ_inj : ∀ p₁ ∈ Γ, ∀ p₂ ∈ Γ, p₁.1 - p₁.2 = p₂.1 - p₂.2 → p₁ = p₂)
    (hL_eq : H (unif Γ hΓ_ne) (fun p : Γ => (p.val.1, p.val.2)) = Real.log (X - Y).card) :
    let ν := unif Γ hΓ_ne; let Xv : Γ → G := fun p => p.val.1; let Yv : Γ → G := fun p => p.val.2
    let g := symmConv ν Xv Yv
    let L : ℝ := Real.log (X - Y).card; let S : ℝ := Real.log (X + Y).card
    (∀ i j, 0 ≤ g i j) ∧ (g 1 1 ≤ S) ∧
    (∀ i j, g i j ≤ g (i + 1) j) ∧ (∀ i j, g i j ≤ g i (j + 1)) ∧
    (∀ i j, g (i + 2) j + g i j ≤ 2 * g (i + 1) j) ∧
    (∀ i j, g i (j + 2) + g i j ≤ 2 * g i (j + 1)) ∧
    (∀ i j, g (i + 1) (j + 1) + g i j ≤ g (i + 1) j + g i (j + 1)) ∧
    (∀ i j, L + g i j ≤ g (i + 1) j + g i (j + 1)) ∧
    (∀ i j, g i j ≤ ((i + j : Nat) : ℝ) * S) := by
  intro ν Xv Yv g L S
  have hmemX : ∀ p : Γ, 0 < ν.p p → Xv p ∈ X := fun p _ => (Finset.mem_product.mp (hΓ_sub p.property)).1
  have hmemY : ∀ p : Γ, 0 < ν.p p → Yv p ∈ Y := fun p _ => (Finset.mem_product.mp (hΓ_sub p.property)).2
  have hdi : ∀ p₁ p₂ : Γ, 0 < ν.p p₁ → 0 < ν.p p₂ → Xv p₁ - Yv p₁ = Xv p₂ - Yv p₂ →
      Xv p₁ = Xv p₂ ∧ Yv p₁ = Yv p₂ := fun p₁ p₂ _ _ hdiff => by
    have heq := hΓ_inj p₁.val p₁.property p₂.val p₂.property hdiff
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  let h := hConv ν Xv Yv
  have hh11_le_S : h 1 1 ≤ S := by
    have h11 : h 1 1 = H (ν.prod ν) (fun q => Xv q.1 + Yv q.2) := by
      dsimp only [h]; rw [← (anchorVal_at_conv ν Xv Yv 0 0).2.2.2.2.1]
      have hp : anchorVal ν (convProb ν 0 0) Xv Yv (convSum Xv Yv 0 0) 4 =
          H ((ν.prod ν).prod (convProb ν 0 0)) (fun ω => Xv ω.1.1 + Yv ω.1.2) :=
        H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp [canonicalAnchor, evalSub, evalVec5]
      rw [hp]; exact H_eq_of_same_law (sameLaw_prod_fst (ν.prod ν) (convProb ν 0 0) (fun q => Xv q.1 + Yv q.2))
    rw [h11]; refine H_le_log_card (ν.prod ν) (fun q => Xv q.1 + Yv q.2) (X + Y) hXY_add fun q _ => ?_
    exact Finset.add_mem_add (hmemX q.1 (by dsimp only [ν, unif]; positivity))
      (hmemY q.2 (by dsimp only [ν, unif]; positivity))
  have hh_mono_i : ∀ i j, h i j ≤ h (i + 1) j := fun i j => by
    dsimp only [h]; rw [← hConv_add_X]; exact H_indep_add_ge_left (convProb ν i j) ν (convSum Xv Yv i j) Xv
  have hh_mono_j : ∀ i j, h i j ≤ h i (j + 1) := fun i j => by
    dsimp only [h]; rw [← hConv_add_Y]; exact H_indep_add_ge_left (convProb ν i j) ν (convSum Xv Yv i j) Yv
  have hh_subadd_i : ∀ i j, h (i + 1) j ≤ h i j + h 1 0 := fun i j => by
    dsimp only [h]; rw [← hConv_add_X, hConv_10]
    have h1 := H_comp_le ((convProb ν i j).prod ν) (fun ω => (convSum Xv Yv i j ω.1, Xv ω.2)) (fun p => p.1 + p.2)
    rwa [H_prod (convProb ν i j) ν (convSum Xv Yv i j) Xv] at h1
  have hh_subadd_j : ∀ i j, h i (j + 1) ≤ h i j + h 0 1 := fun i j => by
    dsimp only [h]; rw [← hConv_add_Y, hConv_01]
    have h1 := H_comp_le ((convProb ν i j).prod ν) (fun ω => (convSum Xv Yv i j ω.1, Yv ω.2)) (fun p => p.1 + p.2)
    rwa [H_prod (convProb ν i j) ν (convSum Xv Yv i j) Yv] at h1
  have hh_le_sumS : ∀ i j, h i j ≤ ((i + j : Nat) : ℝ) * S := by
    have h10_S : h 1 0 ≤ S := le_trans (hh_mono_j 1 0) hh11_le_S
    have h01_S : h 0 1 ≤ S := le_trans (hh_mono_i 0 1) hh11_le_S
    intro i j; induction i generalizing j with
    | zero => induction j with
      | zero => simp [h, hConv_00]
      | succ j ihj =>
        have := hh_subadd_j 0 j
        rw [show ((0 + (j + 1) : Nat) : ℝ) = ((0 + j : Nat) : ℝ) + 1 from by push_cast; ring]; linarith
    | succ i ihi =>
      have := hh_subadd_i i j; have := ihi j
      rw [show ((i + 1 + j : Nat) : ℝ) = ((i + j : Nat) : ℝ) + 1 from by push_cast; ring]; linarith
  have hcomm_left : ∀ (i j : Nat) (Z : Γ → G),
      H (ν.prod (convProb ν i j)) (fun ω => Z ω.1 + convSum Xv Yv i j ω.2) =
      H ((convProb ν i j).prod ν) (fun ω => convSum Xv Yv i j ω.1 + Z ω.2) := fun i j Z => by
    let e : Γ × ConvSpace Γ i j ≃ ConvSpace Γ i j × Γ := Equiv.prodComm _ _
    apply H_eq_of_same_law; intro v; unfold mass
    refine Finset.sum_equiv e (fun ω => by simp [Finset.mem_filter, e, Equiv.prodComm_apply, add_comm])
      (fun ω _ => by show ν.p ω.1 * (convProb ν i j).p ω.2 = (convProb ν i j).p ω.2 * ν.p ω.1; ring)
  have htriple_eq : ∀ (i j : Nat) (Z₁ Z₂ : Γ → G),
      H ((ν.prod (convProb ν i j)).prod ν) (fun ω => Z₁ ω.1.1 + convSum Xv Yv i j ω.1.2 + Z₂ ω.2) =
      H ((ν.prod ν).prod (convProb ν i j)) (fun ω => Z₁ ω.1.1 + Z₂ ω.1.2 + convSum Xv Yv i j ω.2) := fun i j Z₁ Z₂ => by
    let e : (Γ × ConvSpace Γ i j) × Γ ≃ (Γ × Γ) × ConvSpace Γ i j :=
      { toFun := fun ω => ((ω.1.1, ω.2), ω.1.2), invFun := fun q => ((q.1.1, q.2), q.1.2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    apply H_eq_of_same_law; intro v; unfold mass
    refine Finset.sum_equiv e (fun ω => ?_) (fun ω _ => by
      show ν.p ω.1.1 * (convProb ν i j).p ω.1.2 * ν.p ω.2 = ν.p ω.1.1 * ν.p ω.2 * (convProb ν i j).p ω.1.2; ring)
    have hadd : Z₁ ω.1.1 + convSum Xv Yv i j ω.1.2 + Z₂ ω.2 = Z₁ ω.1.1 + Z₂ ω.2 + convSum Xv Yv i j ω.1.2 := by abel
    simp [Finset.mem_filter, e, hadd]
  have hh_mad : ∀ (i j : Nat) (Z₁ Z₂ : Γ → G),
      H ((ν.prod ν).prod (convProb ν i j)) (fun ω => Z₁ ω.1.1 + Z₂ ω.1.2 + convSum Xv Yv i j ω.2) + h i j ≤
      H ((convProb ν i j).prod ν) (fun ω => convSum Xv Yv i j ω.1 + Z₁ ω.2) +
      H ((convProb ν i j).prod ν) (fun ω => convSum Xv Yv i j ω.1 + Z₂ ω.2) := fun i j Z₁ Z₂ => by
    have hm := madiman_submodularity ν (convProb ν i j) ν Z₁ (convSum Xv Yv i j) Z₂
    rwa [htriple_eq, hcomm_left i j Z₁] at hm
  have hh_conc_i : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j := fun i j => by
    have hm := hh_mad i j Xv Xv
    rw [(hConv_add_XY_helper ν (convProb ν i j) Xv Yv (convSum Xv Yv i j) i j (fun _ => rfl)).2.2.1, hConv_add_X] at hm
    linarith
  have hh_conc_j : ∀ i j, h i (j + 2) + h i j ≤ 2 * h i (j + 1) := fun i j => by
    have hm := hh_mad i j Yv Yv
    rw [(hConv_add_XY_helper ν (convProb ν i j) Xv Yv (convSum Xv Yv i j) i j (fun _ => rfl)).2.2.2.2, hConv_add_Y] at hm
    linarith
  have hh_mad2d : ∀ i j, h (i + 1) (j + 1) + h i j ≤ h (i + 1) j + h i (j + 1) := fun i j => by
    have hm := hh_mad i j Xv Yv
    rwa [(hConv_add_XY_helper ν (convProb ν i j) Xv Yv (convSum Xv Yv i j) i j (fun _ => rfl)).2.2.2.1,
         hConv_add_X, hConv_add_Y] at hm
  have hh_link : ∀ i j, L + h i j ≤ h (i + 1) j + h i (j + 1) := fun i j => by
    have hl := coupled_ruzsa_link ν (convProb ν i j) Xv Yv (convSum Xv Yv i j) hdi
    rwa [hL_eq, hcomm_left i j Xv, hcomm_left i j Yv, hConv_add_X, hConv_add_Y] at hl
  have hh_nn : ∀ i j, 0 ≤ h i j := fun i j => H_nonneg _ _
  refine ⟨fun i j => by dsimp only [g, symmConv]; linarith [hh_nn i j, hh_nn j i],
    by dsimp only [g, symmConv]; linarith,
    fun i j => by dsimp only [g, symmConv]; linarith [hh_mono_i i j, hh_mono_j j i],
    fun i j => by dsimp only [g, symmConv]; linarith [hh_mono_j i j, hh_mono_i j i],
    fun i j => by dsimp only [g, symmConv]; linarith [hh_conc_i i j, hh_conc_j j i],
    fun i j => by dsimp only [g, symmConv]; linarith [hh_conc_j i j, hh_conc_i j i],
    fun i j => by dsimp only [g, symmConv]; linarith [hh_mad2d i j, hh_mad2d j i],
    fun i j => by dsimp only [g, symmConv]; linarith [hh_link i j, hh_link j i],
    fun i j => by dsimp only [g, symmConv]; have h2 := hh_le_sumS j i; rw [Nat.add_comm j i] at h2; linarith [hh_le_sumS i j]⟩

lemma master_mono_eval {f : Nat → ℝ} (hf1 : f 1 = 0)
    (den : Int) (hden : (0 : ℝ) ≤ den) (w : Int) (hw : 0 < w)
    (i₁ j₁ i₂ j₂ : Nat) (hi1 : i₁ < 31) (hj1 : j₁ < 31) (hi2 : i₂ < 31) (hj2 : j₂ < 31)
    {g1 g2 : ℝ} (hslot1 : f (gridSlot i₁ j₁) = g1) (hslot2 : f (gridSlot i₂ j₂) = g2) (hle : g1 ≤ g2) :
    (addGrid10 (addGrid10 PagedLinForm.zero (gridSlot i₁ j₁) (w * den))
      (gridSlot i₂ j₂) (-(w * den))).eval f ≤ 0 := by
  rw [eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 hi2 hj2),
      eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 hi1 hj1),
      PagedLinForm.eval_zero, hslot1, hslot2]
  push_cast; nlinarith [mul_nonneg (by exact_mod_cast le_of_lt hw : (0 : ℝ) ≤ w) hden]

lemma master_conc_eval {f : Nat → ℝ} (hf1 : f 1 = 0)
    (den : Int) (hden : (0 : ℝ) ≤ den) (w : Int) (hw : 0 < w)
    (i₀ j₀ i₁ j₁ i₂ j₂ : Nat)
    (hi0 : i₀ < 31) (hj0 : j₀ < 31) (hi1 : i₁ < 31) (hj1 : j₁ < 31) (hi2 : i₂ < 31) (hj2 : j₂ < 31)
    {g0 g1 g2 : ℝ} (hs0 : f (gridSlot i₀ j₀) = g0) (hs1 : f (gridSlot i₁ j₁) = g1) (hs2 : f (gridSlot i₂ j₂) = g2)
    (hle : g2 + g0 ≤ 2 * g1) :
    (addGrid10 (addGrid10 (addGrid10 PagedLinForm.zero (gridSlot i₂ j₂) (w * den))
      (gridSlot i₀ j₀) (w * den)) (gridSlot i₁ j₁) (-(2 * w * den))).eval f ≤ 0 := by
  rw [eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 hi1 hj1),
      eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 hi0 hj0),
      eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 hi2 hj2),
      PagedLinForm.eval_zero, hs0, hs1, hs2]
  push_cast; nlinarith [mul_nonneg (by exact_mod_cast le_of_lt hw : (0 : ℝ) ≤ w) hden]

end CertChecker

end C3aGHR
