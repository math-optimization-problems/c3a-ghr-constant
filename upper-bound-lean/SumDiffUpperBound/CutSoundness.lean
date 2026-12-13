module

public import SumDiffUpperBound.CutBlockIndependence


@[expose] public section

open scoped Classical Pointwise

namespace C3aGHR

namespace CertChecker

open FinProb NonShannon

section CutSoundness

private lemma anchors_match {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (c : CutCert) (hanc_ok : checkAnchors c.allowDiv2 c.subs c.anchorWits = true)
    (hG : GroupCond G c.allowDiv2)
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (hdi : ∀ ω₁ ω₂, 0 < ν.p ω₁ → 0 < ν.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ →
      X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂) :
    ∀ k < 12, H ((ν.prod ν).prod μ_U) (cutEv X Y U (c.subs.get k)) = anchorVal ν μ_U X Y U k := by
  intro k hk
  unfold checkAnchors at hanc_ok; rw [Bool.and_eq_true] at hanc_ok
  have hk_ok := List.all_eq_true.mp hanc_ok.2 k (List.mem_range.mpr hk)
  cases hget : c.anchorWits[k]? with
  | none => rw [hget] at hk_ok; simp at hk_ok
  | some p =>
    rw [hget] at hk_ok; simp only [Bool.and_eq_true] at hk_ok
    exact wit_H_eq hG ν μ_U X Y U hdi _ _ p.1 p.2 hk_ok.1 hk_ok.2

private lemma cut_supportTarget_le {G Ω₁ Ω_U : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype Ω₁] [Fintype Ω_U]
    (X_set Y_set : Finset G) (hXY : (X_set + Y_set).Nonempty)
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (hmemX : ∀ ω, 0 < ν.p ω → X ω ∈ X_set) (hmemY : ∀ ω, 0 < ν.p ω → Y ω ∈ Y_set) :
    ∀ sid < 4, H ((ν.prod ν).prod μ_U) (cutEv X Y U (supportTarget sid)) ≤
      Real.log (X_set + Y_set).card := by
  let μ := (ν.prod ν).prod μ_U
  have hsum_le : ∀ (f : (Ω₁ × Ω₁) × Ω_U → G),
      (∀ ω, 0 < μ.p ω → f ω ∈ X_set + Y_set) →
      H μ (fun ω => [f ω]) ≤ Real.log (X_set + Y_set).card := fun f hf => by
    have h1 : H μ (fun ω => [f ω]) = H μ f := H_eq_of_same_partition μ _ _ fun _ _ _ _ => by simp
    rw [h1]; exact H_le_log_card μ f (X_set + Y_set) hXY hf
  intro sid hsid
  let g (f : (Ω₁ × Ω₁) × Ω_U → G) := ∀ ω, 0 < μ.p ω → f ω ∈ X_set + Y_set
  have hrun : ∀ (l : List Vec5) (f : (Ω₁ × Ω₁) × Ω_U → G),
      (∀ ω, cutEv X Y U l ω = [f ω]) → g f → H μ (cutEv X Y U l) ≤ Real.log (X_set + Y_set).card :=
    fun l f hl hf => le_trans (le_of_eq (H_eq_of_same_partition μ _ _ fun ω₁ ω₂ _ _ => by
      simp [hl ω₁, hl ω₂])) (hsum_le f hf)
  have hcase : sid = 0 ∨ sid = 1 ∨ sid = 2 ∨ sid = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact hrun _ (fun ω => X ω.1.1 + Y ω.1.1) (fun _ => by simp [cutEv, evalSub, supportTarget, evalVec5])
      fun ω hω => Finset.add_mem_add (hmemX _ (pos_triple ν μ_U ω hω).1) (hmemY _ (pos_triple ν μ_U ω hω).1)
  · exact hrun _ (fun ω => X ω.1.2 + Y ω.1.2) (fun _ => by simp [cutEv, evalSub, supportTarget, evalVec5])
      fun ω hω => Finset.add_mem_add (hmemX _ (pos_triple ν μ_U ω hω).2.1) (hmemY _ (pos_triple ν μ_U ω hω).2.1)
  · exact hrun _ (fun ω => X ω.1.1 + Y ω.1.2) (fun _ => by simp [cutEv, evalSub, supportTarget, evalVec5])
      fun ω hω => Finset.add_mem_add (hmemX _ (pos_triple ν μ_U ω hω).1) (hmemY _ (pos_triple ν μ_U ω hω).2.1)
  · exact hrun _ (fun ω => X ω.1.2 + Y ω.1.1) (fun _ => by simp [cutEv, evalSub, supportTarget, evalVec5]; exact add_comm _ _)
      fun ω hω => Finset.add_mem_add (hmemX _ (pos_triple ν μ_U ω hω).2.1) (hmemY _ (pos_triple ν μ_U ω hω).1)

private lemma cut_ns_core (tree : PagedLinForm) (hF : Nat → ℝ) (w : Int) (hval : Nat → ℝ)
    (bound : Nat) (masks : List (Nat × Int × Nat × Witness × Witness))
    (hw : 0 < w) (htree_nn : 0 ≤ tree.eval hF)
    (htree_ok : (tree.merge (PagedLinForm.mergeAll 6
      (masks.map fun t => PagedLinForm.zero.add t.1 (-t.2.1)))).allZero = true)
    (hms_ok : masks.all (fun t => t.1 < bound && t.2.2.1 < 256) = true)
    (hmatch : ∀ t ∈ masks, hF t.1 = hval t.2.2.1) :
    (PagedLinForm.mergeAll 6 (masks.map fun t => PagedLinForm.zero.add t.2.2.1 (-(w * t.2.1)))).eval hval ≤ 0 := by
  have hm_eq : (PagedLinForm.mergeAll 6 (masks.map fun t => PagedLinForm.zero.add t.1 (-t.2.1))).eval hF =
      -(masks.map fun t => (t.2.1 : ℝ) * hval t.2.2.1).sum := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; simp only [Function.comp_def]
    rw [List.map_congr_left (g := fun t => -((t.2.1 : ℝ) * hval t.2.2.1)) fun t ht => by
      have htok := List.all_eq_true.mp hms_ok t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      rw [PagedLinForm.eval_add _ _ _ _ htok.1, PagedLinForm.eval_zero, zero_add, hmatch t ht]
      push_cast; ring]
    exact list_map_neg_sum masks _
  have hu_eq : (PagedLinForm.mergeAll 6 (masks.map fun t => PagedLinForm.zero.add t.2.2.1 (-(w * t.2.1)))).eval hval =
      -(w : ℝ) * (masks.map fun t => (t.2.1 : ℝ) * hval t.2.2.1).sum := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; simp only [Function.comp_def]
    rw [List.map_congr_left (g := fun t => -((w : ℝ) * ((t.2.1 : ℝ) * hval t.2.2.1))) fun t ht => by
      have htok := List.all_eq_true.mp hms_ok t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      rw [PagedLinForm.eval_add _ _ _ _ htok.2, PagedLinForm.eval_zero]; push_cast; ring]
    exact list_map_mul_neg_sum masks (w : ℝ) _
  have htree_zero := PagedLinForm.eval_allZero _ hF htree_ok
  rw [PagedLinForm.eval_merge, hm_eq] at htree_zero
  have hsum_nn : 0 ≤ (masks.map fun t => (t.2.1 : ℝ) * hval t.2.2.1).sum := by linarith
  have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw
  rw [hu_eq]; nlinarith

private lemma cut_ubRow_submod_le {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (c : CutCert) (hG : GroupCond G c.allowDiv2)
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (hdi : ∀ ω₁ ω₂, 0 < ν.p ω₁ → 0 < ν.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂)
    (w : Int) (ui uj us um : Nat) (wj wmi wmj : Witness)
    (hr : checkUbRow c.allowDiv2 c.subs (.submod w ui uj us um wj wmi wmj) = true) :
    (ubRowTree (.submod w ui uj us um wj wmi wmj)).eval
      (fun u => H ((ν.prod ν).prod μ_U) (cutEv X Y U (c.subs.get u))) ≤ 0 := by
  let μ := (ν.prod ν).prod μ_U
  let hval (u : Nat) : ℝ := H μ (cutEv X Y U (c.subs.get u))
  simp only [checkUbRow, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hw, hui⟩, huj⟩, hus⟩, hum⟩, hwj⟩, hwmi⟩, hwmj⟩ := hr
  simp only [ubRowTree]
  rw [PagedLinForm.eval_add _ _ _ _ huj, PagedLinForm.eval_add _ _ _ _ hui,
      PagedLinForm.eval_add _ _ _ _ hum, PagedLinForm.eval_add _ _ _ _ hus, PagedLinForm.eval_zero]
  have hcond : ∀ u m wm, checkWitness c.allowDiv2 (c.subs.get m) (c.subs.get u) wm = true →
      H μ (fun ω => (cutEv X Y U (c.subs.get u) ω, cutEv X Y U (c.subs.get m) ω)) = hval u := fun u m wm hwm =>
    le_antisymm
      (by apply H_le_of_finer_partition; intro ω₁ ω₂ h1 h2 heq
          obtain ⟨h1a, h1b, _⟩ := pos_triple ν μ_U ω₁ h1
          obtain ⟨h2a, h2b, _⟩ := pos_triple ν μ_U ω₂ h2
          exact Prod.ext heq (checkWitness_sound hG _ _ _ _ _ _ _ _ _ _
            (hdi ω₁.1.1 ω₂.1.1 h1a h2a) (hdi ω₁.1.2 ω₂.1.2 h1b h2b) _ _ wm hwm heq))
      (H_comp_le μ (fun ω => (cutEv X Y U (c.subs.get u) ω, cutEv X Y U (c.subs.get m) ω)) Prod.fst)
  have hsm := H_submodularity μ (cutEv X Y U (c.subs.get ui)) (cutEv X Y U (c.subs.get uj))
    (cutEv X Y U (c.subs.get um))
  have hA := hcond ui um wmi hwmi; have hB := hcond uj um wmj hwmj
  have hAB : hval us ≤ H μ (fun ω => ((cutEv X Y U (c.subs.get ui) ω,
      cutEv X Y U (c.subs.get uj) ω), cutEv X Y U (c.subs.get um) ω)) := by
    refine le_trans (wit_H_le hG ν μ_U X Y U hdi _ _ wj hwj) ?_
    apply H_le_of_finer_partition; intro ω₁ ω₂ _ _ h
    simp only [Prod.mk.injEq] at h; have h1 := h.1.1; have h2 := h.1.2
    simp only [cutEv, evalSub] at h1 h2; simp only [cutEv, evalSub, List.map_append]; rw [h1, h2]
  have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw
  push_cast; nlinarith

private lemma cut_eqRow_zero {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (c : CutCert) (hG : GroupCond G c.allowDiv2)
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (hdi : ∀ ω₁ ω₂, 0 < ν.p ω₁ → 0 < ν.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂)
    (r : EqRow) (hr : checkEqRow c.allowDiv2 c.subs r = true) :
    (eqRowTree r).eval (fun u => H ((ν.prod ν).prod μ_U) (cutEv X Y U (c.subs.get u))) = 0 := by
  let μ := (ν.prod ν).prod μ_U
  cases r with
  | zero _ u =>
    simp only [checkEqRow, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hr
    simp only [eqRowTree]
    rw [PagedLinForm.eval_add _ _ _ _ hr.1, PagedLinForm.eval_zero, zero_add]
    have hz : H μ (cutEv X Y U (c.subs.get u)) = 0 := by
      unfold cutEv evalSub; rw [hr.2]; exact H_const μ []
    rw [hz, mul_zero]
  | swap _ a b wf wb =>
    simp only [checkEqRow, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨ha, hb⟩, ⟨hwf, hwb⟩⟩ := hr
    simp only [eqRowTree]
    rw [PagedLinForm.eval_add _ _ _ _ hb, PagedLinForm.eval_add _ _ _ _ ha, PagedLinForm.eval_zero]
    have hswap_law : H μ (cutEv X Y U (c.subs.get a)) =
        H μ (cutEv X Y U ((c.subs.get a).map swapVec5)) := by
      let e : (Ω₁ × Ω₁) × Ω_U ≃ (Ω₁ × Ω₁) × Ω_U :=
        { toFun := fun ω => ((ω.1.2, ω.1.1), ω.2), invFun := fun ω => ((ω.1.2, ω.1.1), ω.2),
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      apply H_eq_of_same_law; intro v; unfold mass
      refine Finset.sum_equiv e (fun ω => ?_) (fun ω _ => by
        show ν.p ω.1.1 * ν.p ω.1.2 * μ_U.p ω.2 = ν.p ω.1.2 * ν.p ω.1.1 * μ_U.p ω.2; ring)
      have hev_sw : cutEv X Y U ((c.subs.get a).map swapVec5) (e ω) = cutEv X Y U (c.subs.get a) ω := by
        simp only [cutEv, evalSub, List.map_map, Function.comp_def]
        refine List.map_congr_left fun r _ => ?_
        show r.2.2.1 • X ω.1.2 + r.2.2.2.1 • Y ω.1.2 + r.1 • X ω.1.1 + r.2.1 • Y ω.1.1 + r.2.2.2.2 • U ω.2 =
             r.1 • X ω.1.1 + r.2.1 • Y ω.1.1 + r.2.2.1 • X ω.1.2 + r.2.2.2.1 • Y ω.1.2 + r.2.2.2.2 • U ω.2
        abel
      simp [Finset.mem_filter, hev_sw]
    rw [hswap_law.trans (wit_H_eq hG ν μ_U X Y U hdi _ _ _ _ hwf hwb).symm]; push_cast; ring
  | indep _ j a b wf wb =>
    simp only [checkEqRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨hj, ha⟩, hb⟩, hdisj⟩, ⟨hwf, hwb⟩⟩ := hr
    simp only [eqRowTree]
    rw [PagedLinForm.eval_add _ _ _ _ hb, PagedLinForm.eval_add _ _ _ _ ha,
        PagedLinForm.eval_add _ _ _ _ hj, PagedLinForm.eval_zero]
    have hjeq := (wit_H_eq hG ν μ_U X Y U hdi _ _ _ _ hwf hwb).trans
      (H_indep_blocks ν μ_U X Y U (c.subs.get a) (c.subs.get b) hdisj)
    change H μ (cutEv X Y U (c.subs.get j)) = H μ (cutEv X Y U (c.subs.get a)) +
      H μ (cutEv X Y U (c.subs.get b)) at hjeq
    rw [hjeq]; push_cast; ring

theorem verifyCut_sound {G Ω₁ Ω_U : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype Ω₁] [Fintype Ω_U]
    (c : CutCert) (hvalid : CutValid c) (hG : GroupCond G c.allowDiv2)
    (X_set Y_set : Finset G) (hXY : (X_set + Y_set).Nonempty)
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (hmemX : ∀ ω, 0 < ν.p ω → X ω ∈ X_set) (hmemY : ∀ ω, 0 < ν.p ω → Y ω ∈ Y_set)
    (hdi : ∀ ω₁ ω₂, 0 < ν.p ω₁ → 0 < ν.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ →
      X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂) :
    ((List.range 12).map fun k =>
      ((c.yAnc[k]?.getD 0 : Int) : ℝ) * anchorVal ν μ_U X Y U k).sum ≤
      (c.rhsS : ℝ) * Real.log (X_set + Y_set).card := by
  rcases hvalid with ⟨_, hanc_ok, hub_ok, heq_ok, hdr_ok, hab_ok, hrhs_eq, htot_all⟩
  let μ := (ν.prod ν).prod μ_U
  let hval (u : Nat) : ℝ := H μ (cutEv X Y U (c.subs.get u))
  let S : ℝ := Real.log (X_set + Y_set).card
  have hanc_eq := anchors_match c hanc_ok hG ν μ_U X Y U hdi
  have hsup_le := cut_supportTarget_le X_set Y_set hXY ν μ_U X Y U hmemX hmemY
  have hUb_le : (PagedLinForm.mergeAll 9 (c.ubRows.map ubRowTree)).eval hval ≤ (c.rhsS : ℝ) * S := by
    rw [PagedLinForm.eval_mergeAll, List.map_map, ← hrhs_eq]
    have hsum_le : ∀ (l : List UbRow), l.all (checkUbRow c.allowDiv2 c.subs) = true →
        (l.map fun r => (ubRowTree r).eval hval).sum ≤ ((l.map ubRowRhs).sum : Int) * S := by
      intro l; induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hall; simp only [List.all_cons, Bool.and_eq_true] at hall
        have hrest := ih hall.2; simp only [List.map_cons, List.sum_cons, Int.cast_add]
        have hr_le : (ubRowTree r).eval hval ≤ (ubRowRhs r : ℝ) * S := by
          have hr := hall.1
          cases r with
          | support w u sid wit =>
            simp only [checkUbRow, Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨⟨⟨hw, hu⟩, hsid⟩, hwit⟩ := hr
            simp only [ubRowTree, ubRowRhs]
            rw [PagedLinForm.eval_add _ _ _ _ hu, PagedLinForm.eval_zero, zero_add]
            exact mul_le_mul_of_nonneg_left
              (le_trans (wit_H_le hG ν μ_U X Y U hdi _ _ wit hwit) (hsup_le sid hsid))
              (by exact_mod_cast le_of_lt hw)
          | mono w us ub wit =>
            simp only [checkUbRow, Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨⟨⟨hw, hus⟩, hub⟩, hwit⟩ := hr
            simp only [ubRowTree, ubRowRhs, Int.cast_zero, zero_mul]
            rw [PagedLinForm.eval_add _ _ _ _ hub, PagedLinForm.eval_add _ _ _ _ hus, PagedLinForm.eval_zero]
            have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw
            have hle := wit_H_le hG ν μ_U X Y U hdi _ _ wit hwit; push_cast; nlinarith
          | submod w ui uj us um wj wmi wmj =>
            simpa [ubRowRhs] using cut_ubRow_submod_le c hG ν μ_U X Y U hdi w ui uj us um wj wmi wmj hr
          | ns4_dfz7 w v0 v1 v2 v3 masks =>
            simp only [checkUbRow, Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨⟨⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩, hms⟩, htr⟩ := hr
            simp only [ubRowTree, ubRowRhs, Int.cast_zero, zero_mul]
            refine cut_ns_core dfz7Tree _ w hval 16 masks hw (eval_dfz7Tree_nonneg μ
              (cutEv X Y U (c.subs.get v0)) (cutEv X Y U (c.subs.get v1))
              (cutEv X Y U (c.subs.get v2)) (cutEv X Y U (c.subs.get v3))) htr ?_ ?_
            · rw [List.all_eq_true]; intro t ht
              have htok := List.all_eq_true.mp hms t ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢; exact ⟨htok.1.1.2, htok.1.2⟩
            · intro t ht; have htok := List.all_eq_true.mp hms t ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
              exact (joinMask4_eq μ X Y U _ _ _ _ t.1).trans
                (wit_H_eq hG ν μ_U X Y U hdi _ _ _ _ htok.2.1 htok.2.2).symm
          | ns5 w fam k v0 v1 v2 v3 v4 masks =>
            simp only [checkUbRow, Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨⟨⟨⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩, _⟩, hms⟩, htr⟩ := hr
            simp only [ubRowTree, ubRowRhs, Int.cast_zero, zero_mul]
            refine cut_ns_core (ns5Tree fam k) _ w hval 32 masks hw (eval_ns5Tree_nonneg μ
              (cutEv X Y U (c.subs.get v0)) (cutEv X Y U (c.subs.get v1))
              (cutEv X Y U (c.subs.get v2)) (cutEv X Y U (c.subs.get v3))
              (cutEv X Y U (c.subs.get v4)) fam k) htr ?_ ?_
            · rw [List.all_eq_true]; intro t ht
              have htok := List.all_eq_true.mp hms t ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢; exact ⟨htok.1.1.2, htok.1.2⟩
            · intro t ht; have htok := List.all_eq_true.mp hms t ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
              exact (joinMask5_eq μ X Y U _ _ _ _ _ t.1).trans
                (wit_H_eq hG ν μ_U X Y U hdi _ _ _ _ htok.2.1 htok.2.2).symm
        linarith
    exact hsum_le c.ubRows hub_ok
  have hEq_zero : (PagedLinForm.mergeAll 9 (c.eqRows.map eqRowTree)).eval hval = 0 := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx; obtain ⟨r, hr_mem, rfl⟩ := hx
    exact cut_eqRow_zero c hG ν μ_U X Y U hdi r (List.all_eq_true.mp heq_ok r hr_mem)
  have hDr_le : (PagedLinForm.mergeAll 8 (c.drops.map fun p => PagedLinForm.zero.add p.1 (-p.2))).eval hval ≤ 0 := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; refine list_sum_nonpos _ fun x hx => ?_
    rw [List.mem_map] at hx; obtain ⟨p, hp_mem, rfl⟩ := hx
    have hp := List.all_eq_true.mp hdr_ok p hp_mem; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    change (PagedLinForm.zero.add p.1 (-p.2)).eval hval ≤ 0
    rw [PagedLinForm.eval_add _ _ _ _ hp.1, PagedLinForm.eval_zero, zero_add]
    have hc : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast le_of_lt hp.2
    have hh : 0 ≤ hval p.1 := H_nonneg _ _; push_cast; nlinarith
  have hAb_le : (PagedLinForm.mergeAll 8 (c.absorbs.map fun p =>
      ((PagedLinForm.zero.add p.1 p.2).add 0 (-(2 * p.2))).add 6 (-p.2))).eval hval ≤ 0 := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; refine list_sum_nonpos _ fun x hx => ?_
    rw [List.mem_map] at hx; obtain ⟨p, hp_mem, rfl⟩ := hx
    have hp := List.all_eq_true.mp hab_ok p hp_mem; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    change (((PagedLinForm.zero.add p.1 p.2).add 0 (-(2 * p.2))).add 6 (-p.2)).eval hval ≤ 0
    rw [PagedLinForm.eval_add _ _ _ _ (by omega), PagedLinForm.eval_add _ _ _ _ (by omega),
        PagedLinForm.eval_add _ _ _ _ hp.1, PagedLinForm.eval_zero]
    have he : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast le_of_lt hp.2
    have hle := cut_absorb_bound ν μ_U X Y U (c.subs.get p.1)
    rw [← hanc_eq 0 (by omega), ← hanc_eq 6 (by omega)] at hle; push_cast; nlinarith
  have hAnc_eq : (PagedLinForm.mergeAll 5 ((List.range 12).map fun k =>
      match c.yAnc[k]? with
      | none => PagedLinForm.zero
      | some v => PagedLinForm.zero.add k (-v))).eval hval =
      -((List.range 12).map fun k => ((c.yAnc[k]?.getD 0 : Int) : ℝ) * anchorVal ν μ_U X Y U k).sum := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; simp only [Function.comp_def]
    rw [List.map_congr_left (g := fun k => -(((c.yAnc[k]?.getD 0 : Int) : ℝ) * anchorVal ν μ_U X Y U k))
      fun k hk => by cases hget : c.yAnc[k]? with
      | none => rw [PagedLinForm.eval_zero]; simp
      | some v =>
        rw [PagedLinForm.eval_add _ _ _ _ (by omega), PagedLinForm.eval_zero]
        dsimp only [hval]
        rw [hanc_eq k (List.mem_range.mp hk)]
        simp]
    exact list_map_neg_sum (List.range 12) _
  have htot := htot_all hval
  rw [PagedLinForm.eval_merge, PagedLinForm.eval_merge, PagedLinForm.eval_merge, PagedLinForm.eval_merge,
      hEq_zero] at htot
  erw [hAnc_eq] at htot
  linarith

end CutSoundness

end CertChecker

end C3aGHR
