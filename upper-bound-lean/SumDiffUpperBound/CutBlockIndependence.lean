module

public import SumDiffUpperBound.MaskFormsAndCutSpec


@[expose] public section

open scoped Classical Pointwise

namespace C3aGHR

namespace CertChecker

open FinProb NonShannon

private lemma coord_eq_smul {G : Type*} [AddCommGroup G] (c : Int) (g₁ g₂ : G)
    (h : c ≠ 0 → g₁ = g₂) : c • g₁ = c • g₂ := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [h hc]

private lemma subBlockMask_fold_zero (m : Nat) :
    ∀ (l : List Vec5) (acc : Nat),
      ((l.foldl (fun acc v =>
        let b0 := if v.1 != 0 || v.2.1 != 0 then 1 else 0
        let b1 := if v.2.2.1 != 0 || v.2.2.2.1 != 0 then 2 else 0
        let b2 := if v.2.2.2.2 != 0 then 4 else 0
        acc ||| b0 ||| b1 ||| b2) acc) &&& m) = 0 →
      (acc &&& m) = 0 ∧ ∀ v ∈ l,
        (v.1 ≠ 0 ∨ v.2.1 ≠ 0 → m.testBit 0 = false) ∧
        (v.2.2.1 ≠ 0 ∨ v.2.2.2.1 ≠ 0 → m.testBit 1 = false) ∧
        (v.2.2.2.2 ≠ 0 → m.testBit 2 = false) := by
  intro l
  induction l with
  | nil => intro acc h; exact ⟨h, fun _ hv => by simp at hv⟩
  | cons v vs ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    obtain ⟨hacc', hvs⟩ := ih _ h
    have hbit : ∀ k, (acc &&& m).testBit k = false ∧
        ((if v.1 != 0 || v.2.1 != 0 then 1 else 0) &&& m).testBit k = false ∧
        ((if v.2.2.1 != 0 || v.2.2.2.1 != 0 then 2 else 0) &&& m).testBit k = false ∧
        ((if v.2.2.2.2 != 0 then 4 else 0) &&& m).testBit k = false := by
      intro k
      have hk : (((acc ||| (if v.1 != 0 || v.2.1 != 0 then 1 else 0) |||
          (if v.2.2.1 != 0 || v.2.2.2.1 != 0 then 2 else 0) |||
          (if v.2.2.2.2 != 0 then 4 else 0)) &&& m).testBit k) = false := by
        rw [hacc']; exact Nat.zero_testBit k
      simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hk ⊢
      rcases hk with ⟨⟨⟨ha, hb0⟩, hb1⟩, hb2⟩ | hm0
      · exact ⟨Or.inl ha, Or.inl hb0, Or.inl hb1, Or.inl hb2⟩
      · exact ⟨Or.inr hm0, Or.inr hm0, Or.inr hm0, Or.inr hm0⟩
    refine ⟨Nat.eq_of_testBit_eq (fun k => (hbit k).1.trans (Nat.zero_testBit k).symm), ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨?_, ?_, ?_⟩
      · intro hne
        have hcond : (w.1 != 0 || w.2.1 != 0) = true := by rcases hne with h | h <;> simp [h]
        have hb := (hbit 0).2.1
        simp only [hcond, ↓reduceIte, Nat.testBit_and] at hb
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hb
      · intro hne
        have hcond : (w.2.2.1 != 0 || w.2.2.2.1 != 0) = true := by rcases hne with h | h <;> simp [h]
        have hb := (hbit 1).2.2.1
        simp only [hcond, ↓reduceIte, Nat.testBit_and] at hb
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hb
      · intro hne
        have hcond : (w.2.2.2.2 != 0) = true := by simp [hne]
        have hb := (hbit 2).2.2.2
        simp only [hcond, ↓reduceIte, Nat.testBit_and] at hb
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hb
    · exact hvs w hw

lemma evalSub_eq_of_blocks {G : Type*} [AddCommGroup G]
    (rows : List Vec5) (m : Nat) (hm : (subBlockMask rows &&& m) = 0)
    (x1 y1 x2 y2 u x1' y1' x2' y2' u' : G)
    (h0 : m.testBit 0 = false → x1 = x1' ∧ y1 = y1')
    (h1 : m.testBit 1 = false → x2 = x2' ∧ y2 = y2')
    (h2 : m.testBit 2 = false → u = u') :
    evalSub rows x1 y1 x2 y2 u = evalSub rows x1' y1' x2' y2' u' := by
  have hprops := (subBlockMask_fold_zero m rows 0 hm).2
  unfold evalSub
  refine List.map_congr_left fun v hv => ?_
  obtain ⟨hp0, hp1, hp2⟩ := hprops v hv
  unfold evalVec5
  rw [coord_eq_smul v.1 x1 x1' (fun h => (h0 (hp0 (Or.inl h))).1),
      coord_eq_smul v.2.1 y1 y1' (fun h => (h0 (hp0 (Or.inr h))).2),
      coord_eq_smul v.2.2.1 x2 x2' (fun h => (h1 (hp1 (Or.inl h))).1),
      coord_eq_smul v.2.2.2.1 y2 y2' (fun h => (h1 (hp1 (Or.inr h))).2),
      coord_eq_smul v.2.2.2.2 u u' (fun h => h2 (hp2 h))]

lemma subBlockMask_lt_8 (rows : List Vec5) : subBlockMask rows < 8 := by
  have h : ∀ (l : List Vec5) (acc : Nat), acc < 8 →
      l.foldl (fun acc v =>
        let b0 := if v.1 != 0 || v.2.1 != 0 then 1 else 0
        let b1 := if v.2.2.1 != 0 || v.2.2.2.1 != 0 then 2 else 0
        let b2 := if v.2.2.2.2 != 0 then 4 else 0
        acc ||| b0 ||| b1 ||| b2) acc < 8 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons v vs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hb0 : (if v.1 != 0 || v.2.1 != 0 then 1 else 0) < 8 := by split_ifs <;> omega
      have hb1 : (if v.2.2.1 != 0 || v.2.2.2.1 != 0 then 2 else 0) < 8 := by split_ifs <;> omega
      have hb2 : (if v.2.2.2.2 != 0 then 4 else 0) < 8 := by split_ifs <;> omega
      have or8 : ∀ {p q : Nat}, p < 8 → q < 8 → (p ||| q) < 8 := fun hp hq =>
        Nat.or_lt_two_pow (n := 3) hp hq
      exact ih _ (or8 (or8 (or8 hacc hb0) hb1) hb2)
  exact h rows 0 (by omega)

lemma H_pair_of_prod_equiv {Ω α β γ δ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β]
    (μ : FinProb Ω) (μL : FinProb α) (μR : FinProb β) (e : Ω ≃ α × β)
    (hwt : ∀ ω, μ.p ω = (μL.prod μR).p (e ω))
    (fA : Ω → γ) (fB : Ω → δ) (gA : α → γ) (gB : β → δ)
    (hA : ∀ ω, fA ω = gA (e ω).1) (hB : ∀ ω, fB ω = gB (e ω).2) :
    H μ (fun ω => (fA ω, fB ω)) = H μ fA + H μ fB := by
  have hlaw_pair : SameLaw μ (fun ω => (fA ω, fB ω))
      (μL.prod μR) (fun p => (gA p.1, gB p.2)) := by
    intro v; unfold mass
    refine Finset.sum_equiv e (fun ω => by simp [hA ω, hB ω]) (fun ω _ => hwt ω)
  have hlaw_A : SameLaw μ fA μL gA := by
    have h1 : SameLaw μ fA (μL.prod μR) (fun p => gA p.1) := by
      intro v; unfold mass
      refine Finset.sum_equiv e (fun ω => by simp [hA ω]) (fun ω _ => hwt ω)
    exact fun v => (h1 v).trans (sameLaw_prod_fst μL μR gA v)
  have hlaw_B : SameLaw μ fB μR gB := by
    have h1 : SameLaw μ fB (μL.prod μR) (fun p => gB p.2) := by
      intro v; unfold mass
      refine Finset.sum_equiv e (fun ω => by simp [hB ω]) (fun ω _ => hwt ω)
    exact fun v => (h1 v).trans (sameLaw_prod_snd μL μR gB v)
  rw [H_eq_of_same_law hlaw_pair, H_eq_of_same_law hlaw_A, H_eq_of_same_law hlaw_B, H_prod]

private lemma disjoint_mask3_cases : ∀ mA mB : Fin 8,
    (mA.val &&& mB.val) = 0 →
    mA.val = 0 ∨ mB.val = 0 ∨
    ((mA.val &&& 4) = 0 ∧ (mB.val &&& 3) = 0) ∨
    ((mA.val &&& 6) = 0 ∧ (mB.val &&& 1) = 0) ∨
    ((mA.val &&& 2) = 0 ∧ (mB.val &&& 5) = 0) ∨
    ((mB.val &&& 4) = 0 ∧ (mA.val &&& 3) = 0) ∨
    ((mB.val &&& 6) = 0 ∧ (mA.val &&& 1) = 0) ∨
    ((mB.val &&& 2) = 0 ∧ (mA.val &&& 5) = 0) := by decide

private lemma abs_bit {n k : Nat} (hk : n.testBit k = true) :
    ∀ {P : Prop}, n.testBit k = false → P := fun h =>
  absurd (h.symm.trans hk) (by decide)

lemma H_indep_blocks {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (rowsA rowsB : List Vec5)
    (hdisj : (subBlockMask rowsA &&& subBlockMask rowsB) = 0) :
    let μ := (ν.prod ν).prod μ_U
    let ev (rows : List Vec5) (ω : (Ω₁ × Ω₁) × Ω_U) : List G :=
      evalSub rows (X ω.1.1) (Y ω.1.1) (X ω.1.2) (Y ω.1.2) (U ω.2)
    H μ (ev (rowsA ++ rowsB)) = H μ (ev rowsA) + H μ (ev rowsB) := by
  intro μ ev
  have hmA_lt := subBlockMask_lt_8 rowsA
  have hmB_lt := subBlockMask_lt_8 rowsB
  have hev_app : H μ (ev (rowsA ++ rowsB)) = H μ (fun ω => (ev rowsA ω, ev rowsB ω)) := by
    apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
    simp only [ev, evalSub, List.map_append, Prod.mk.injEq]
    constructor
    · intro h
      have hlen : (rowsA.map (fun v => evalVec5 v (X ω₁.1.1) (Y ω₁.1.1) (X ω₁.1.2) (Y ω₁.1.2) (U ω₁.2))).length =
          (rowsA.map (fun v => evalVec5 v (X ω₂.1.1) (Y ω₂.1.1) (X ω₂.1.2) (Y ω₂.1.2) (U ω₂.2))).length := by simp
      exact List.append_inj h hlen
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  rw [hev_app]
  have hconst0 : ∀ r, subBlockMask r = 0 → ∀ ω, ev r ω = evalSub r 0 0 0 0 0 := fun r hr ω =>
    evalSub_eq_of_blocks r 7 (by rw [hr]; rfl) _ _ _ _ _ _ _ _ _ _
      (abs_bit (by decide : (7 : Nat).testBit 0 = true))
      (abs_bit (by decide : (7 : Nat).testBit 1 = true))
      (abs_bit (by decide : (7 : Nat).testBit 2 = true))
  have hsplit_01_2 : ∀ rA rB, (subBlockMask rA &&& 4) = 0 → (subBlockMask rB &&& 3) = 0 →
      H μ (fun ω => (ev rA ω, ev rB ω)) = H μ (ev rA) + H μ (ev rB) := fun rA rB hA4 hB3 =>
    H_pair_of_prod_equiv μ (ν.prod ν) μ_U (Equiv.refl _) (fun _ => rfl) (ev rA) (ev rB)
      (fun p => evalSub rA (X p.1) (Y p.1) (X p.2) (Y p.2) 0) (fun u => evalSub rB 0 0 0 0 (U u))
      (fun ω => evalSub_eq_of_blocks rA 4 hA4 _ _ _ _ _ _ _ _ _ _
        (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (abs_bit (by decide : (4 : Nat).testBit 2 = true)))
      (fun ω => evalSub_eq_of_blocks rB 3 hB3 _ _ _ _ _ _ _ _ _ _
        (abs_bit (by decide : (3 : Nat).testBit 0 = true))
        (abs_bit (by decide : (3 : Nat).testBit 1 = true)) (fun _ => rfl))
  have hsplit_0_12 : ∀ rA rB, (subBlockMask rA &&& 6) = 0 → (subBlockMask rB &&& 1) = 0 →
      H μ (fun ω => (ev rA ω, ev rB ω)) = H μ (ev rA) + H μ (ev rB) := fun rA rB hA6 hB1 =>
    H_pair_of_prod_equiv μ ν (ν.prod μ_U) (Equiv.prodAssoc Ω₁ Ω₁ Ω_U)
      (fun ω => by dsimp only [μ, prod, Equiv.prodAssoc]; exact mul_assoc _ _ _) (ev rA) (ev rB)
      (fun p1 => evalSub rA (X p1) (Y p1) 0 0 0) (fun q => evalSub rB 0 0 (X q.1) (Y q.1) (U q.2))
      (fun ω => evalSub_eq_of_blocks rA 6 hA6 _ _ _ _ _ _ _ _ _ _
        (fun _ => ⟨rfl, rfl⟩)
        (abs_bit (by decide : (6 : Nat).testBit 1 = true))
        (abs_bit (by decide : (6 : Nat).testBit 2 = true)))
      (fun ω => evalSub_eq_of_blocks rB 1 hB1 _ _ _ _ _ _ _ _ _ _
        (abs_bit (by decide : (1 : Nat).testBit 0 = true)) (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl))
  have hsplit_02_1 : ∀ rA rB, (subBlockMask rA &&& 2) = 0 → (subBlockMask rB &&& 5) = 0 →
      H μ (fun ω => (ev rA ω, ev rB ω)) = H μ (ev rA) + H μ (ev rB) := fun rA rB hA2 hB5 => by
    let e : (Ω₁ × Ω₁) × Ω_U ≃ (Ω₁ × Ω_U) × Ω₁ :=
      { toFun := fun ω => ((ω.1.1, ω.2), ω.1.2), invFun := fun p => ((p.1.1, p.2), p.1.2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact H_pair_of_prod_equiv μ (ν.prod μ_U) ν e
      (fun ω => by show ν.p ω.1.1 * ν.p ω.1.2 * μ_U.p ω.2 = ν.p ω.1.1 * μ_U.p ω.2 * ν.p ω.1.2; ring)
      (ev rA) (ev rB) (fun p => evalSub rA (X p.1) (Y p.1) 0 0 (U p.2))
      (fun p2 => evalSub rB 0 0 (X p2) (Y p2) 0)
      (fun ω => evalSub_eq_of_blocks rA 2 hA2 _ _ _ _ _ _ _ _ _ _
        (fun _ => ⟨rfl, rfl⟩) (abs_bit (by decide : (2 : Nat).testBit 1 = true)) (fun _ => rfl))
      (fun ω => evalSub_eq_of_blocks rB 5 hB5 _ _ _ _ _ _ _ _ _ _
        (abs_bit (by decide : (5 : Nat).testBit 0 = true)) (fun _ => ⟨rfl, rfl⟩)
        (abs_bit (by decide : (5 : Nat).testBit 2 = true)))
  have hswapAB : H μ (fun ω => (ev rowsB ω, ev rowsA ω)) = H μ (ev rowsB) + H μ (ev rowsA) →
      H μ (fun ω => (ev rowsA ω, ev rowsB ω)) = H μ (ev rowsA) + H μ (ev rowsB) := fun h => by
    have hp : H μ (fun ω => (ev rowsA ω, ev rowsB ω)) = H μ (fun ω => (ev rowsB ω, ev rowsA ω)) :=
      H_eq_of_same_partition μ _ _ fun _ _ _ _ => by simp [Prod.mk.injEq]; tauto
    linarith
  rcases disjoint_mask3_cases ⟨subBlockMask rowsA, hmA_lt⟩ ⟨subBlockMask rowsB, hmB_lt⟩ hdisj with
    hA0 | hB0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc := hconst0 rowsA hA0
    have hH0 : H μ (ev rowsA) = 0 := by
      rw [show ev rowsA = fun _ => evalSub rowsA 0 0 0 0 0 from funext hc]; exact H_const μ _
    have hp : H μ (fun ω => (ev rowsA ω, ev rowsB ω)) = H μ (ev rowsB) :=
      H_eq_of_same_partition μ _ _ fun ω₁ ω₂ _ _ => by simp [hc ω₁, hc ω₂]
    linarith
  · have hc := hconst0 rowsB hB0
    have hH0 : H μ (ev rowsB) = 0 := by
      rw [show ev rowsB = fun _ => evalSub rowsB 0 0 0 0 0 from funext hc]; exact H_const μ _
    have hp : H μ (fun ω => (ev rowsA ω, ev rowsB ω)) = H μ (ev rowsA) :=
      H_eq_of_same_partition μ _ _ fun ω₁ ω₂ _ _ => by simp [hc ω₁, hc ω₂]
    linarith
  · exact hsplit_01_2 rowsA rowsB h1 h2
  · exact hsplit_0_12 rowsA rowsB h1 h2
  · exact hsplit_02_1 rowsA rowsB h1 h2
  · exact hswapAB (hsplit_01_2 rowsB rowsA h1 h2)
  · exact hswapAB (hsplit_0_12 rowsB rowsA h1 h2)
  · exact hswapAB (hsplit_02_1 rowsB rowsA h1 h2)

noncomputable def anchorVal {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G) (k : Nat) : ℝ :=
  H ((ν.prod ν).prod μ_U) (fun ω =>
    evalSub (canonicalAnchor k) (X ω.1.1) (Y ω.1.1) (X ω.1.2) (Y ω.1.2) (U ω.2))

def formNeg (t : PagedLinForm) : PagedLinForm := t.neg

lemma eval_formNeg (t : PagedLinForm) (f : Nat → ℝ) :
    (formNeg t).eval f = -t.eval f := t.eval_neg f

lemma eval_eq_of_merge_neg_allZero (t₁ t₂ : PagedLinForm)
    (h : (t₁.merge (formNeg t₂)).allZero = true) (f : Nat → ℝ) :
    t₁.eval f = t₂.eval f := by
  have hz := PagedLinForm.eval_allZero _ f h
  rw [PagedLinForm.eval_merge, eval_formNeg] at hz; linarith

lemma mergeAll_eval_append (fuel₀ fuel₁ fuel₂ : Nat)
    (ts₁ ts₂ : List PagedLinForm) (f : Nat → ℝ) :
    (PagedLinForm.mergeAll fuel₀ (ts₁ ++ ts₂)).eval f =
      (PagedLinForm.mergeAll fuel₁ ts₁).eval f + (PagedLinForm.mergeAll fuel₂ ts₂).eval f := by
  rw [PagedLinForm.eval_mergeAll, PagedLinForm.eval_mergeAll, PagedLinForm.eval_mergeAll,
      List.map_append, List.sum_append]

structure CutValid (c : CutCert) : Prop where
  hylen : (c.yAnc.length == 12) = true
  hanc_ok : checkAnchors c.allowDiv2 c.subs c.anchorWits = true
  hub_ok : c.ubRows.all (checkUbRow c.allowDiv2 c.subs) = true
  heq_ok : c.eqRows.all (checkEqRow c.allowDiv2 c.subs) = true
  hdr_ok : c.drops.all (fun p => p.1 < 256 && 0 < p.2) = true
  hab_ok : c.absorbs.all (fun p => p.1 < 256 && 0 < p.2) = true
  hrhs_eq : (c.ubRows.map ubRowRhs).sum = c.rhsS
  htot : ∀ hval : Nat → ℝ,
    (((((PagedLinForm.mergeAll 9 (c.ubRows.map ubRowTree)).merge
         (PagedLinForm.mergeAll 9 (c.eqRows.map eqRowTree))).merge
        (PagedLinForm.mergeAll 8 (c.drops.map fun p => PagedLinForm.zero.add p.1 (-p.2)))).merge
       (PagedLinForm.mergeAll 8 (c.absorbs.map fun p =>
         ((PagedLinForm.zero.add p.1 p.2).add 0 (-(2 * p.2))).add 6 (-p.2)))).merge
      (PagedLinForm.mergeAll 5 ((List.range 12).map fun k =>
        match c.yAnc[k]? with
        | none => PagedLinForm.zero
        | some v => PagedLinForm.zero.add k (-v)))).eval hval = 0

lemma CutValid.of_verifyCut {c : CutCert} (hcert : verifyCut c = true) : CutValid c := by
  unfold verifyCut at hcert
  have hylen : (c.yAnc.length == 12) = true := by
    cases h : (c.yAnc.length == 12) <;> simp [h] at hcert ⊢
  rw [hylen] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have hanc_ok : checkAnchors c.allowDiv2 c.subs c.anchorWits = true := by
    cases h : checkAnchors c.allowDiv2 c.subs c.anchorWits <;> simp [h] at hcert ⊢
  rw [hanc_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have hub_ok : c.ubRows.all (checkUbRow c.allowDiv2 c.subs) = true := by
    cases h : c.ubRows.all (checkUbRow c.allowDiv2 c.subs) <;> simp [h] at hcert ⊢
  rw [hub_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have heq_ok : c.eqRows.all (checkEqRow c.allowDiv2 c.subs) = true := by
    cases h : c.eqRows.all (checkEqRow c.allowDiv2 c.subs) <;> simp [h] at hcert ⊢
  rw [heq_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have hdr_ok : c.drops.all (fun p => p.1 < 256 && 0 < p.2) = true := by
    cases h : c.drops.all (fun p => p.1 < 256 && 0 < p.2) <;> simp [h] at hcert ⊢
  rw [hdr_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have hab_ok : c.absorbs.all (fun p => p.1 < 256 && 0 < p.2) = true := by
    cases h : c.absorbs.all (fun p => p.1 < 256 && 0 < p.2) <;> simp [h] at hcert ⊢
  rw [hab_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have hrhs_eq : (c.ubRows.map ubRowRhs).sum = c.rhsS := by
    cases h : ((c.ubRows.map ubRowRhs).sum == c.rhsS)
    · rw [h] at hcert; simp at hcert
    · exact beq_iff_eq.mp h
  have hrhs_b : ((c.ubRows.map ubRowRhs).sum == c.rhsS) = true := beq_iff_eq.mpr hrhs_eq
  rw [hrhs_b] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  exact ⟨hylen, hanc_ok, hub_ok, heq_ok, hdr_ok, hab_ok, hrhs_eq,
    fun hval => PagedLinForm.eval_allZero _ hval hcert⟩

lemma cut_absorb_bound {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G) (rows : List Vec5) :
    H ((ν.prod ν).prod μ_U) (cutEv X Y U rows) ≤
      2 * anchorVal ν μ_U X Y U 0 + anchorVal ν μ_U X Y U 6 := by
  let μ := (ν.prod ν).prod μ_U
  have h0 : anchorVal ν μ_U X Y U 0 = H ν (fun p => (X p, Y p)) := by
    have h1 : anchorVal ν μ_U X Y U 0 = H μ (fun ω => (X ω.1.1, Y ω.1.1)) :=
      H_eq_of_same_partition μ _ _ fun _ _ _ _ => by simp [canonicalAnchor, evalSub, evalVec5]
    rw [h1]; exact H_eq_of_same_law fun v =>
      (sameLaw_prod_fst (ν.prod ν) μ_U (fun q => (X q.1, Y q.1)) v).trans
        (sameLaw_prod_fst ν ν (fun p => (X p, Y p)) v)
  have h6 : anchorVal ν μ_U X Y U 6 = H μ_U U := by
    have h1 : anchorVal ν μ_U X Y U 6 = H μ (fun ω => U ω.2) :=
      H_eq_of_same_partition μ _ _ fun _ _ _ _ => by simp [canonicalAnchor, evalSub, evalVec5]
    rw [h1]; exact H_eq_of_same_law (sameLaw_prod_snd (ν.prod ν) μ_U U)
  have hle_all : H μ (cutEv X Y U rows) ≤
      H μ (fun ω => (((X ω.1.1, Y ω.1.1), (X ω.1.2, Y ω.1.2)), U ω.2)) := by
    apply H_le_of_finer_partition; intro ω₁ ω₂ _ _ h
    simp only [Prod.mk.injEq] at h; obtain ⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, hu⟩ := h
    simp [cutEv, evalSub, hx1, hy1, hx2, hy2, hu]
  have hprod_all : H μ (fun ω => (((X ω.1.1, Y ω.1.1), (X ω.1.2, Y ω.1.2)), U ω.2)) =
      2 * H ν (fun p => (X p, Y p)) + H μ_U U := by
    rw [H_prod (ν.prod ν) μ_U (fun q => ((X q.1, Y q.1), (X q.2, Y q.2))) U,
        H_prod ν ν (fun p => (X p, Y p)) (fun p => (X p, Y p))]
    ring
  linarith

end CertChecker

end C3aGHR
