module

public import SumDiffUpperBound.WitnessAlgebra
public import SumDiffUpperBound.MaskFormsAndCutSpec
public import SumDiffUpperBound.CutBlockIndependence
public import SumDiffUpperBound.CutSoundness
public import SumDiffUpperBound.ConvolutionGrid


@[expose] public section

open scoped Classical Pointwise

namespace C3aGHR

namespace CertChecker

open FinProb NonShannon

theorem verifyMasterGrid_sound {G : Type u} [AddCommGroup G] [DecidableEq G]
    (m : MasterCert) (hmaster : MasterValid m) (hcuts : ∀ c ∈ m.cuts, CutValid c)
    (hG : GroupCond G m.allowDiv2) (X Y : Finset G) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (m.P_int : ℝ) * Real.log (X - Y).card ≤ (m.Q_int : ℝ) * Real.log (X + Y).card := by
  rcases hmaster with ⟨hpos_ok, hdiv_ok, hrows_ok, hdr_ok, hab_ok, hrhs_eq, htot_all⟩
  let rhsRows := (m.rows.map (masterRowRhs m.denomSub m.cuts)).sum
  let rhsAbs := (m.absorbs.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_ok
  have hdenR : (0 : ℝ) ≤ (m.denomSub : ℝ) := by exact_mod_cast le_of_lt hpos_ok.1.1
  obtain ⟨Γ, hΓ_sub, hΓ_card, hΓ_inj⟩ := coupling_exists X Y
  have hcard_sub_eq : Γ.card = (X - Y).card := hΓ_card
  have hXY_sub_ne : (X - Y).Nonempty := by obtain ⟨x, hx⟩ := hX; obtain ⟨y, hy⟩ := hY; exact ⟨x - y, Finset.sub_mem_sub hx hy⟩
  have hXY_add_ne : (X + Y).Nonempty := by obtain ⟨x, hx⟩ := hX; obtain ⟨y, hy⟩ := hY; exact ⟨x + y, Finset.add_mem_add hx hy⟩
  have hΓ_ne : Γ.Nonempty := Finset.card_pos.mp (hcard_sub_eq.symm ▸ hXY_sub_ne.card_pos)
  let ν : FinProb Γ := unif Γ hΓ_ne
  let Xv : Γ → G := fun p => p.val.1; let Yv : Γ → G := fun p => p.val.2
  have hmemX : ∀ p : Γ, 0 < ν.p p → Xv p ∈ X := fun p _ => (Finset.mem_product.mp (hΓ_sub p.property)).1
  have hmemY : ∀ p : Γ, 0 < ν.p p → Yv p ∈ Y := fun p _ => (Finset.mem_product.mp (hΓ_sub p.property)).2
  have hdi : ∀ p₁ p₂ : Γ, 0 < ν.p p₁ → 0 < ν.p p₂ → Xv p₁ - Yv p₁ = Xv p₂ - Yv p₂ →
      Xv p₁ = Xv p₂ ∧ Yv p₁ = Yv p₂ := fun p₁ p₂ _ _ hdiff => by
    have heq := hΓ_inj p₁.val p₁.property p₂.val p₂.property hdiff; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hdi_swap : ∀ p₁ p₂ : Γ, 0 < ν.p p₁ → 0 < ν.p p₂ → Yv p₁ - Xv p₁ = Yv p₂ - Xv p₂ →
      Yv p₁ = Yv p₂ ∧ Xv p₁ = Xv p₂ := fun p₁ p₂ h1 h2 hdiff => by
    have hdiff' : Xv p₁ - Yv p₁ = Xv p₂ - Yv p₂ := by simpa only [neg_sub] using congrArg Neg.neg hdiff
    obtain ⟨hx, hy⟩ := hdi p₁ p₂ h1 h2 hdiff'; exact ⟨hy, hx⟩
  let L : ℝ := Real.log (X - Y).card; let S : ℝ := Real.log (X + Y).card
  have hL_eq : H ν (fun p => (Xv p, Yv p)) = L := by
    have hp : H ν (fun p => (Xv p, Yv p)) = H ν (fun p : Γ => p.val) :=
      H_eq_of_same_partition ν _ _ fun p₁ p₂ _ _ => by simp [Xv, Yv]
    rw [hp, H_unif Γ hΓ_ne, hcard_sub_eq]
  have hL_swap : H ν (fun p => (Yv p, Xv p)) = L :=
    (H_eq_of_same_partition ν _ _ fun _ _ _ _ => by simp [Prod.mk.injEq]; tauto).trans hL_eq
  let h := hConv ν Xv Yv; let g := symmConv ν Xv Yv
  let f (slot : Nat) : ℝ := if slot = 0 then L else g ((slot - 1) / 31) ((slot - 1) % 31)
  have hf0 : f 0 = L := rfl
  have hf_slot : ∀ i j, i < 31 → j < 31 → f (gridSlot i j) = g i j := fun i j hi hj => by
    have hne : gridSlot i j ≠ 0 := by unfold gridSlot; omega
    dsimp only [f]; rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hne]; unfold gridSlot
    split_ifs with hle
    · rw [show 1 + (i * 31 + j) - 1 = i * 31 + j from by omega,
          show (i * 31 + j) / 31 = i from by omega, show (i * 31 + j) % 31 = j from by omega]
    · rw [show 1 + (j * 31 + i) - 1 = j * 31 + i from by omega,
          show (j * 31 + i) / 31 = j from by omega, show (j * 31 + i) % 31 = i from by omega]
      dsimp only [g, symmConv]; ring
  have hf1 : f 1 = 0 := by
    rw [show (1 : Nat) = gridSlot 0 0 from rfl, hf_slot 0 0 (by omega) (by omega)]
    dsimp only [g, symmConv, h]; rw [hConv_00]; ring
  obtain ⟨hg_nonneg, hg11_le_S, hg_mono_i, hg_mono_j, hg_conc_i, hg_conc_j, hg_mad2d, hg_link, hg_le_sumS⟩ :=
    conv_grid_props X Y hXY_add_ne hΓ_ne hΓ_sub hΓ_inj hL_eq
  have hucut_g : ∀ cid (hcid : cid < m.cuts.length) (si sj : Nat), si < 29 → sj < 29 →
      let c := m.cuts[cid]
      ((List.range 12).map fun k => ((c.yAnc[k]?.getD 0 : Int) : ℝ) * f (gridAnchorSlot k si sj)).sum ≤
        (c.rhsS : ℝ) * S := by
    intro cid hcid si sj hsi hsj c
    have hc_ok : CutValid c := hcuts c (List.getElem_mem hcid)
    have hc_div : c.allowDiv2 = m.allowDiv2 := by simpa using List.all_eq_true.mp hdiv_ok c (List.getElem_mem hcid)
    have hGc : GroupCond G c.allowDiv2 := hc_div ▸ hG
    have hfwd := verifyCut_sound c hc_ok hGc X Y hXY_add_ne ν (convProb ν si sj) Xv Yv (convSum Xv Yv si sj) hmemX hmemY hdi
    have hYX_add : Y + X = X + Y := add_comm Y X
    have hbwd := verifyCut_sound c hc_ok hGc Y X (hYX_add ▸ hXY_add_ne) ν (convProb ν si sj) Yv Xv (convSum Yv Xv si sj) hmemY hmemX hdi_swap
    rw [hYX_add] at hbwd
    have hAf := anchorVal_at_conv ν Xv Yv si sj; have hAb := anchorVal_at_conv ν Yv Xv si sj
    have hgrid_avg : ∀ a b (ha : a < 31) (hb : b < 31) {x1 x2 : ℝ},
        x1 = h a b → x2 = hConv ν Yv Xv a b → (x1 + x2) / 2 = f (gridSlot a b) := fun a b ha hb {x1 x2} h1 h2 => by
      rw [hf_slot a b ha hb, h1, h2, hConv_swap_XY ν Xv Yv]
      rfl
    have havg : ∀ k < 12,
        (anchorVal ν (convProb ν si sj) Xv Yv (convSum Xv Yv si sj) k +
         anchorVal ν (convProb ν si sj) Yv Xv (convSum Yv Xv si sj) k) / 2 = f (gridAnchorSlot k si sj) := by
      intro k hk
      have hk12 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
      rcases hk12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [gridAnchorSlot]
      · rw [hAf.1, hAb.1, hL_eq, hL_swap, hf0]; ring
      · exact hgrid_avg 1 0 (by omega) (by omega) hAf.2.1 hAb.2.1
      · exact hgrid_avg 0 1 (by omega) (by omega) hAf.2.2.1 hAb.2.2.1
      · exact hgrid_avg 2 0 (by omega) (by omega) hAf.2.2.2.1 hAb.2.2.2.1
      · exact hgrid_avg 1 1 (by omega) (by omega) hAf.2.2.2.2.1 hAb.2.2.2.2.1
      · exact hgrid_avg 0 2 (by omega) (by omega) hAf.2.2.2.2.2.1 hAb.2.2.2.2.2.1
      · exact hgrid_avg si sj (by omega) (by omega) hAf.2.2.2.2.2.2.1 hAb.2.2.2.2.2.2.1
      · exact hgrid_avg (si + 1) sj (by omega) (by omega) hAf.2.2.2.2.2.2.2.1 hAb.2.2.2.2.2.2.2.1
      · exact hgrid_avg si (sj + 1) (by omega) (by omega) hAf.2.2.2.2.2.2.2.2.1 hAb.2.2.2.2.2.2.2.2.1
      · exact hgrid_avg (si + 2) sj (by omega) (by omega) hAf.2.2.2.2.2.2.2.2.2.1 hAb.2.2.2.2.2.2.2.2.2.1
      · exact hgrid_avg (si + 1) (sj + 1) (by omega) (by omega) hAf.2.2.2.2.2.2.2.2.2.2.1 hAb.2.2.2.2.2.2.2.2.2.2.1
      · exact hgrid_avg si (sj + 2) (by omega) (by omega) hAf.2.2.2.2.2.2.2.2.2.2.2 hAb.2.2.2.2.2.2.2.2.2.2.2
    have hsum_avg : ((List.range 12).map fun k => ((c.yAnc[k]?.getD 0 : Int) : ℝ) * f (gridAnchorSlot k si sj)).sum =
        (((List.range 12).map fun k => ((c.yAnc[k]?.getD 0 : Int) : ℝ) * anchorVal ν (convProb ν si sj) Xv Yv (convSum Xv Yv si sj) k).sum +
         ((List.range 12).map fun k => ((c.yAnc[k]?.getD 0 : Int) : ℝ) * anchorVal ν (convProb ν si sj) Yv Xv (convSum Yv Xv si sj) k).sum) / 2 := by
      rw [List.map_congr_left (g := fun k => (((c.yAnc[k]?.getD 0 : Int) : ℝ) * anchorVal ν (convProb ν si sj) Xv Yv (convSum Xv Yv si sj) k +
        ((c.yAnc[k]?.getD 0 : Int) : ℝ) * anchorVal ν (convProb ν si sj) Yv Xv (convSum Yv Xv si sj) k) / 2)
        fun k hk => by rw [← havg k (List.mem_range.mp hk)]; ring]
      generalize List.range 12 = ks; induction ks with | nil => simp | cons _ _ ih => simp [ih]; ring
    rw [hsum_avg]; linarith
  have hRows_le : (PagedLinForm.mergeAll 8 (m.rows.map (masterRowTree m.denomSub m.cuts))).eval f ≤ (rhsRows : ℝ) * S := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; dsimp only [rhsRows]
    have hsum_le : ∀ (l : List MasterRow), l.all (checkMasterRow m.cuts.length) = true →
        (l.map fun r => (masterRowTree m.denomSub m.cuts r).eval f).sum ≤ ((l.map (masterRowRhs m.denomSub m.cuts)).sum : Int) * S := by
      intro l; induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hall; simp only [List.all_cons, Bool.and_eq_true] at hall
        have hrest := ih hall.2; simp only [List.map_cons, List.sum_cons, Int.cast_add]
        have hr_le : (masterRowTree m.denomSub m.cuts r).eval f ≤ (masterRowRhs m.denomSub m.cuts r : ℝ) * S := by
          have hr := hall.1
          cases r with
          | g11_le_S w =>
            simp only [checkMasterRow, decide_eq_true_eq] at hr; simp only [masterRowTree, masterRowRhs]
            rw [eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)), PagedLinForm.eval_zero, zero_add,
                hf_slot 1 1 (by omega) (by omega)]
            push_cast; nlinarith [hg11_le_S, mul_nonneg (by exact_mod_cast le_of_lt hr : (0 : ℝ) ≤ w) hdenR]
          | mono_i w i j =>
            simp only [checkMasterRow, Bool.and_eq_true, decide_eq_true_eq] at hr; obtain ⟨⟨hw, hi⟩, hj⟩ := hr
            simpa [masterRowTree, masterRowRhs] using master_mono_eval hf1 m.denomSub hdenR w hw i j (i + 1) j
              (by omega) hj (by omega) hj (hf_slot i j (by omega) hj) (hf_slot (i + 1) j (by omega) hj) (hg_mono_i i j)
          | mono_j w i j =>
            simp only [checkMasterRow, Bool.and_eq_true, decide_eq_true_eq] at hr; obtain ⟨⟨hw, hi⟩, hj⟩ := hr
            simpa [masterRowTree, masterRowRhs] using master_mono_eval hf1 m.denomSub hdenR w hw i j i (j + 1)
              hi (by omega) hi (by omega) (hf_slot i j hi (by omega)) (hf_slot i (j + 1) hi (by omega)) (hg_mono_j i j)
          | conc_i w i j =>
            simp only [checkMasterRow, Bool.and_eq_true, decide_eq_true_eq] at hr; obtain ⟨⟨hw, hi⟩, hj⟩ := hr
            simpa [masterRowTree, masterRowRhs] using master_conc_eval hf1 m.denomSub hdenR w hw i j (i + 1) j (i + 2) j
              (by omega) hj (by omega) hj (by omega) hj (hf_slot i j (by omega) hj)
              (hf_slot (i + 1) j (by omega) hj) (hf_slot (i + 2) j (by omega) hj) (hg_conc_i i j)
          | conc_j w i j =>
            simp only [checkMasterRow, Bool.and_eq_true, decide_eq_true_eq] at hr; obtain ⟨⟨hw, hi⟩, hj⟩ := hr
            simpa [masterRowTree, masterRowRhs] using master_conc_eval hf1 m.denomSub hdenR w hw i j i (j + 1) i (j + 2)
              hi (by omega) hi (by omega) hi (by omega) (hf_slot i j hi (by omega))
              (hf_slot i (j + 1) hi (by omega)) (hf_slot i (j + 2) hi (by omega)) (hg_conc_j i j)
          | link w i j =>
            simp only [checkMasterRow, Bool.and_eq_true, decide_eq_true_eq] at hr; obtain ⟨⟨hw, hi⟩, hj⟩ := hr
            simp only [masterRowTree, masterRowRhs, Int.cast_zero, zero_mul]
            rw [eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)), eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)),
                eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)), eval_addGrid10 _ f hf1 0 _ (by omega),
                PagedLinForm.eval_zero, hf0, hf_slot i j (by omega) (by omega), hf_slot (i + 1) j (by omega) (by omega), hf_slot i (j + 1) (by omega) (by omega)]
            have hle := hg_link i j; push_cast; nlinarith [mul_nonneg (by exact_mod_cast le_of_lt hw : (0 : ℝ) ≤ w) hdenR]
          | madiman2d w i j =>
            simp only [checkMasterRow, Bool.and_eq_true, decide_eq_true_eq] at hr; obtain ⟨⟨hw, hi⟩, hj⟩ := hr
            simp only [masterRowTree, masterRowRhs, Int.cast_zero, zero_mul]
            rw [eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)), eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)),
                eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)), eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 (by omega) (by omega)),
                PagedLinForm.eval_zero, hf_slot (i + 1) (j + 1) (by omega) (by omega), hf_slot i j (by omega) (by omega),
                hf_slot (i + 1) j (by omega) (by omega), hf_slot i (j + 1) (by omega) (by omega)]
            have hle := hg_mad2d i j; push_cast; nlinarith [mul_nonneg (by exact_mod_cast le_of_lt hw : (0 : ℝ) ≤ w) hdenR]
          | ucut w cid si sj =>
            simp only [checkMasterRow, Bool.and_eq_true, decide_eq_true_eq] at hr; obtain ⟨⟨⟨hw, hcid⟩, hsi⟩, hsj⟩ := hr
            have hget : m.cuts[cid]? = some m.cuts[cid] := List.getElem?_eq_getElem hcid
            simp only [masterRowTree, masterRowRhs, hget]
            rw [PagedLinForm.eval_mergeAll, List.map_map]; simp only [Function.comp_def]
            rw [List.map_congr_left (g := fun k => (w : ℝ) * (((m.cuts[cid].yAnc[k]?.getD 0 : Int) : ℝ) * f (gridAnchorSlot k si sj)))
              fun k hk => by rw [eval_addGrid10 _ f hf1 _ _ (gridAnchorSlot_lt_1024 (List.mem_range.mp hk) hsi hsj), PagedLinForm.eval_zero, zero_add]; push_cast; ring]
            have hpull : ((List.range 12).map fun k => (w : ℝ) * (((m.cuts[cid].yAnc[k]?.getD 0 : Int) : ℝ) * f (gridAnchorSlot k si sj))).sum =
                (w : ℝ) * ((List.range 12).map fun k => ((m.cuts[cid].yAnc[k]?.getD 0 : Int) : ℝ) * f (gridAnchorSlot k si sj)).sum := by
              generalize List.range 12 = ks; induction ks with | nil => simp | cons _ _ ih => simp [ih]; ring
            rw [hpull]; have hcut_le := hucut_g cid hcid si sj hsi hsj
            push_cast; nlinarith [show (0 : ℝ) ≤ (w : ℝ) from by exact_mod_cast le_of_lt hw]
        linarith
    exact hsum_le m.rows hrows_ok
  have hDr_le : (PagedLinForm.mergeAll 7 (m.drops.map fun t => addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) (-t.2.2))).eval f ≤ 0 := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; refine list_sum_nonpos _ fun x hx => ?_
    rw [List.mem_map] at hx; obtain ⟨t, ht_mem, rfl⟩ := hx
    have ht := List.all_eq_true.mp hdr_ok t ht_mem; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; obtain ⟨⟨hi, hj⟩, hc⟩ := ht
    change (addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) (-t.2.2)).eval f ≤ 0
    rw [eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 hi hj), PagedLinForm.eval_zero, zero_add, hf_slot t.1 t.2.1 hi hj]
    have hcR : (0 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast le_of_lt hc
    have hnn := hg_nonneg t.1 t.2.1; push_cast; nlinarith
  have hAb_le : (PagedLinForm.mergeAll 7 (m.absorbs.map fun t => addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) t.2.2)).eval f ≤ (rhsAbs : ℝ) * S := by
    rw [PagedLinForm.eval_mergeAll, List.map_map]; dsimp only [rhsAbs]
    have hsum_le : ∀ (l : List (Nat × Nat × Int)), l.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) = true →
        (l.map fun t => (addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) t.2.2).eval f).sum ≤
        ((l.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum : Int) * S := by
      intro l; induction l with
      | nil => intro _; simp
      | cons t ts ih =>
        intro hall; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall; obtain ⟨⟨⟨hi, hj⟩, he⟩, hts⟩ := hall
        have hrest := ih hts; simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [eval_addGrid10 _ f hf1 _ _ (gridSlot_lt_1024 hi hj), PagedLinForm.eval_zero, zero_add, hf_slot t.1 t.2.1 hi hj]
        have heR : (0 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast le_of_lt he
        have hmul : (t.2.2 : ℝ) * g t.1 t.2.1 ≤ ((t.2.2 * Int.ofNat (t.1 + t.2.1) : Int) : ℝ) * S := by
          have h1 := mul_le_mul_of_nonneg_left (hg_le_sumS t.1 t.2.1) heR
          rw [← mul_assoc] at h1
          rwa [show ((t.2.2 * Int.ofNat (t.1 + t.2.1) : Int) : ℝ) = (t.2.2 : ℝ) * ((t.1 + t.2.1 : Nat) : ℝ) from by simp [Int.cast_mul, Int.ofNat_eq_natCast]]
        rw [add_mul]; linarith
    exact hsum_le m.absorbs hab_ok
  have hP_eq : (PagedLinForm.zero.add 0 (-m.P_int)).eval f = -(m.P_int : ℝ) * L := by
    rw [PagedLinForm.eval_add _ _ _ _ (by omega), PagedLinForm.eval_zero, hf0]; push_cast; ring
  have htot := htot_all f
  rw [PagedLinForm.eval_merge, PagedLinForm.eval_merge, PagedLinForm.eval_merge, hP_eq] at htot
  have hQ_cast : (m.Q_int : ℝ) = (rhsRows : ℝ) + (rhsAbs : ℝ) := by rw [← hrhs_eq]; exact Int.cast_add rhsRows rhsAbs
  rw [hQ_cast]; linarith

theorem pair_bound_of_masterCert {G : Type u} [AddCommGroup G] [DecidableEq G]
    (m : MasterCert) (hmaster : MasterValid m) (hcuts : ∀ c ∈ m.cuts, CutValid c)
    (hG : GroupCond G m.allowDiv2) (hP_pos : (0 : ℝ) < (m.P_int : ℝ)) (X Y : Finset G) :
    ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ ((m.Q_int : ℝ) / (m.P_int : ℝ)) := by
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · have hlog := verifyMasterGrid_sound m hmaster hcuts hG X Y hX hY
      have hsub_pos : (0 : ℝ) < ((X - Y).card : ℝ) := by
        obtain ⟨x, hx⟩ := hX; obtain ⟨y, hy⟩ := hY
        exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨x - y, Finset.sub_mem_sub hx hy⟩)
      have hadd_pos : (0 : ℝ) < ((X + Y).card : ℝ) := by
        obtain ⟨x, hx⟩ := hX; obtain ⟨y, hy⟩ := hY
        exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨x + y, Finset.add_mem_add hx hy⟩)
      have hdiv : Real.log ((X - Y).card : ℝ) ≤ ((m.Q_int : ℝ) / (m.P_int : ℝ)) * Real.log ((X + Y).card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hP_pos]; linarith
      rw [← Real.exp_log hsub_pos, Real.rpow_def_of_pos hadd_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hY; subst hY
      simp only [Finset.sub_empty, Finset.add_empty, Finset.card_empty, Nat.cast_zero]; exact Real.rpow_nonneg le_rfl _
  · rw [Finset.not_nonempty_iff_eq_empty] at hX; subst hX
    simp only [Finset.empty_sub, Finset.empty_add, Finset.card_empty, Nat.cast_zero]; exact Real.rpow_nonneg le_rfl _

end CertChecker

end C3aGHR
