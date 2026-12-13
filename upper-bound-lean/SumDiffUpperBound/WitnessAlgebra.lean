module

public import SumDiffUpperBound.FinProbSpaces


@[expose] public section

open scoped Classical Pointwise

namespace C3aGHR

namespace CertChecker

open FinProb

abbrev Vec5 := Int × Int × Int × Int × Int

def scaleVec5 (s : Int) (v : Vec5) : Vec5 :=
  (s * v.1, s * v.2.1, s * v.2.2.1, s * v.2.2.2.1, s * v.2.2.2.2)

def addVec5 (a b : Vec5) : Vec5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def linCombVec5 : List Int → List Vec5 → Vec5
  | c :: cs, v :: vs => addVec5 (scaleVec5 c v) (linCombVec5 cs vs)
  | _, _ => (0, 0, 0, 0, 0)

def evalVec5 {G : Type*} [AddCommGroup G] (v : Vec5) (x1 y1 x2 y2 u : G) : G :=
  v.1 • x1 + v.2.1 • y1 + v.2.2.1 • x2 + v.2.2.2.1 • y2 + v.2.2.2.2 • u

def evalSub {G : Type*} [AddCommGroup G] (rows : List Vec5) (x1 y1 x2 y2 u : G) : List G :=
  rows.map (fun v => evalVec5 v x1 y1 x2 y2 u)

def TwoTorsionFree (G : Type*) [AddCommGroup G] : Prop :=
  ∀ g : G, (2 : ℤ) • g = 0 → g = 0

theorem twoTorsionFree_int : TwoTorsionFree ℤ := by
  intro g hg
  simp only [zsmul_eq_mul, Int.cast_ofNat] at hg
  omega

def validScale (allowDiv2 : Bool) (s : Nat) : Bool :=
  if allowDiv2 then s == 1 || s == 2 else s == 1

def GroupCond (G : Type*) [AddCommGroup G] (allowDiv2 : Bool) : Prop :=
  allowDiv2 = true → TwoTorsionFree G

lemma cancel_validScale {G : Type*} [AddCommGroup G] {allowDiv2 : Bool}
    (hG : GroupCond G allowDiv2) {s : Nat} (hs : validScale allowDiv2 s = true)
    {g : G} (hg : (Int.ofNat s) • g = 0) : g = 0 := by
  unfold validScale at hs
  cases allowDiv2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hs
    subst hs; simpa using hg
  | true =>
    simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | rfl
    · simpa using hg
    · exact hG rfl g (by simpa using hg)

lemma evalVec5_addVec5 {G : Type*} [AddCommGroup G] (a b : Vec5) (x1 y1 x2 y2 u : G) :
    evalVec5 (addVec5 a b) x1 y1 x2 y2 u =
      evalVec5 a x1 y1 x2 y2 u + evalVec5 b x1 y1 x2 y2 u := by
  simp only [evalVec5, addVec5, add_zsmul]; abel

lemma evalVec5_scaleVec5 {G : Type*} [AddCommGroup G] (s : Int) (v : Vec5) (x1 y1 x2 y2 u : G) :
    evalVec5 (scaleVec5 s v) x1 y1 x2 y2 u = s • evalVec5 v x1 y1 x2 y2 u := by
  simp only [evalVec5, scaleVec5, smul_add, mul_zsmul]

lemma evalVec5_sub {G : Type*} [AddCommGroup G] (v : Vec5)
    (x1 y1 x2 y2 u x1' y1' x2' y2' u' : G) :
    evalVec5 v (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') =
      evalVec5 v x1 y1 x2 y2 u - evalVec5 v x1' y1' x2' y2' u' := by
  simp only [evalVec5, smul_sub]; abel

lemma evalVec5_linComb_zero {G : Type*} [AddCommGroup G]
    (cs : List Int) (vs : List Vec5) (dx1 dy1 dx2 dy2 du : G)
    (hzero : ∀ v ∈ vs, evalVec5 v dx1 dy1 dx2 dy2 du = 0) :
    evalVec5 (linCombVec5 cs vs) dx1 dy1 dx2 dy2 du = 0 := by
  induction cs generalizing vs with
  | nil => simp [linCombVec5, evalVec5]
  | cons c cs ih =>
    cases vs with
    | nil => simp [linCombVec5, evalVec5]
    | cons v vs =>
      simp only [linCombVec5, evalVec5_addVec5, evalVec5_scaleVec5]
      rw [hzero v (by simp), smul_zero, zero_add]
      exact ih vs (fun w hw => hzero w (by simp [hw]))

structure UnlockStep where
  isD2 : Bool
  scale : Nat
  coeffs : List Int

structure Witness where
  unlocks : List UnlockStep
  exprs : List (Nat × List Int)

def vecD1 : Vec5 := (1, -1, 0, 0, 0)
def vecD2 : Vec5 := (0, 0, 1, -1, 0)
def vecX1 : Vec5 := (1, 0, 0, 0, 0)
def vecY1 : Vec5 := (0, 1, 0, 0, 0)
def vecX2 : Vec5 := (0, 0, 1, 0, 0)
def vecY2 : Vec5 := (0, 0, 0, 1, 0)

def checkUnlocks (allowDiv2 : Bool) : List UnlockStep → List Vec5 → Option (List Vec5)
  | [], cur => some cur
  | st :: rest, cur =>
    let tgt := if st.isD2 then vecD2 else vecD1
    if validScale allowDiv2 st.scale &&
       (linCombVec5 st.coeffs cur == scaleVec5 (Int.ofNat st.scale) tgt) then
      let extra := if st.isD2 then [vecX2, vecY2] else [vecX1, vecY1]
      checkUnlocks allowDiv2 rest (cur ++ extra)
    else none

def checkExprs (allowDiv2 : Bool) (cur : List Vec5) : List Vec5 → List (Nat × List Int) → Bool
  | [], [] => true
  | tv :: tvs, (sc, cs) :: es =>
    validScale allowDiv2 sc &&
    (linCombVec5 cs cur == scaleVec5 (Int.ofNat sc) tv) &&
    checkExprs allowDiv2 cur tvs es
  | _, _ => false

def checkWitness (allowDiv2 : Bool) (target source : List Vec5) (w : Witness) : Bool :=
  match checkUnlocks allowDiv2 w.unlocks source with
  | none => false
  | some cur => checkExprs allowDiv2 cur target w.exprs

private lemma unlockStep_zero {G : Type*} [AddCommGroup G]
    (x1 y1 x2 y2 u x1' y1' x2' y2' u' : G)
    (hdi1 : x1 - y1 = x1' - y1' → x1 = x1' ∧ y1 = y1')
    (hdi2 : x2 - y2 = x2' - y2' → x2 = x2' ∧ y2 = y2')
    (isD2 : Bool)
    (htgt : evalVec5 (if isD2 then vecD2 else vecD1)
      (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') = 0) :
    ∀ v ∈ (if isD2 then [vecX2, vecY2] else [vecX1, vecY1]),
      evalVec5 v (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') = 0 := by
  cases isD2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, vecD1, evalVec5, one_zsmul, neg_smul, zero_zsmul,
      add_zero] at htgt
    have hdiff : x1 - y1 = x1' - y1' :=
      sub_eq_zero.mp (by calc (x1 - y1) - (x1' - y1') = (x1 - x1') + -(y1 - y1') := by abel
        _ = 0 := htgt)
    obtain ⟨hx, hy⟩ := hdi1 hdiff
    intro v hv
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [vecX1, vecY1, evalVec5, hx, hy]
  | true =>
    simp only [↓reduceIte, vecD2, evalVec5, one_zsmul, neg_smul, zero_zsmul, zero_add,
      add_zero] at htgt
    have hdiff : x2 - y2 = x2' - y2' :=
      sub_eq_zero.mp (by calc (x2 - y2) - (x2' - y2') = (x2 - x2') + -(y2 - y2') := by abel
        _ = 0 := htgt)
    obtain ⟨hx, hy⟩ := hdi2 hdiff
    intro v hv
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [vecX2, vecY2, evalVec5, hx, hy]

private lemma checkUnlocks_sound {G : Type*} [AddCommGroup G] {allowDiv2 : Bool}
    (hG : GroupCond G allowDiv2)
    (x1 y1 x2 y2 u x1' y1' x2' y2' u' : G)
    (hdi1 : x1 - y1 = x1' - y1' → x1 = x1' ∧ y1 = y1')
    (hdi2 : x2 - y2 = x2' - y2' → x2 = x2' ∧ y2 = y2')
    (unlocks : List UnlockStep) (cur fin : List Vec5)
    (hok : checkUnlocks allowDiv2 unlocks cur = some fin)
    (hcur : ∀ v ∈ cur, evalVec5 v (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') = 0) :
    ∀ v ∈ fin, evalVec5 v (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') = 0 := by
  induction unlocks generalizing cur with
  | nil =>
    simp only [checkUnlocks, Option.some.injEq] at hok
    subst hok; exact hcur
  | cons st rest ih =>
    simp only [checkUnlocks] at hok
    cases hcond : (validScale allowDiv2 st.scale &&
        (linCombVec5 st.coeffs cur == scaleVec5 (Int.ofNat st.scale)
          (if st.isD2 then vecD2 else vecD1)))
    · rw [hcond] at hok; simp at hok
    · rw [hcond] at hok; simp only [↓reduceIte] at hok
      rw [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨hsc, hlin⟩ := hcond
      have hlc := evalVec5_linComb_zero st.coeffs cur
        (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') hcur
      rw [hlin, evalVec5_scaleVec5] at hlc
      have htgt0 := cancel_validScale hG hsc hlc
      have hextra := unlockStep_zero x1 y1 x2 y2 u x1' y1' x2' y2' u' hdi1 hdi2 st.isD2 htgt0
      refine ih (cur ++ if st.isD2 then [vecX2, vecY2] else [vecX1, vecY1]) hok ?_
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hcur v hv
      · exact hextra v hv

private lemma checkExprs_sound {G : Type*} [AddCommGroup G] {allowDiv2 : Bool}
    (hG : GroupCond G allowDiv2)
    (x1 y1 x2 y2 u x1' y1' x2' y2' u' : G)
    (cur : List Vec5)
    (hcur : ∀ v ∈ cur, evalVec5 v (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') = 0)
    (target : List Vec5) (exprs : List (Nat × List Int))
    (hok : checkExprs allowDiv2 cur target exprs = true) :
    evalSub target x1 y1 x2 y2 u = evalSub target x1' y1' x2' y2' u' := by
  induction target generalizing exprs with
  | nil => simp [evalSub]
  | cons tv tvs ih =>
    cases exprs with
    | nil => simp [checkExprs] at hok
    | cons e es =>
      simp only [checkExprs, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsc, hlin⟩, hrest⟩ := hok
      have hlc := evalVec5_linComb_zero e.2 cur
        (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') hcur
      rw [hlin, evalVec5_scaleVec5] at hlc
      have htv0 : evalVec5 tv (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') = 0 :=
        cancel_validScale hG hsc hlc
      rw [evalVec5_sub] at htv0
      have heq : evalVec5 tv x1 y1 x2 y2 u = evalVec5 tv x1' y1' x2' y2' u' := sub_eq_zero.mp htv0
      simp only [evalSub, List.map_cons, List.cons.injEq]
      exact ⟨heq, ih es hrest⟩

theorem checkWitness_sound {G : Type*} [AddCommGroup G] {allowDiv2 : Bool}
    (hG : GroupCond G allowDiv2)
    (x1 y1 x2 y2 u x1' y1' x2' y2' u' : G)
    (hdi1 : x1 - y1 = x1' - y1' → x1 = x1' ∧ y1 = y1')
    (hdi2 : x2 - y2 = x2' - y2' → x2 = x2' ∧ y2 = y2')
    (target source : List Vec5) (w : Witness)
    (hok : checkWitness allowDiv2 target source w = true)
    (hsrc : evalSub source x1 y1 x2 y2 u = evalSub source x1' y1' x2' y2' u') :
    evalSub target x1 y1 x2 y2 u = evalSub target x1' y1' x2' y2' u' := by
  unfold checkWitness at hok
  cases hu : checkUnlocks allowDiv2 w.unlocks source with
  | none => rw [hu] at hok; simp at hok
  | some cur =>
    rw [hu] at hok
    have hsrc0 : ∀ v ∈ source,
        evalVec5 v (x1 - x1') (y1 - y1') (x2 - x2') (y2 - y2') (u - u') = 0 := by
      intro v hv
      rw [evalVec5_sub]
      have hmap : ∀ (l : List Vec5), evalSub l x1 y1 x2 y2 u = evalSub l x1' y1' x2' y2' u' →
          ∀ w ∈ l, evalVec5 w x1 y1 x2 y2 u = evalVec5 w x1' y1' x2' y2' u' := by
        intro l hl
        induction l with
        | nil => intro _ hw; simp at hw
        | cons a as ihl =>
          simp only [evalSub, List.map_cons, List.cons.injEq] at hl
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hl.1
          · exact ihl hl.2 w hw
      exact sub_eq_zero.mpr (hmap source hsrc v hv)
    have hcur0 := checkUnlocks_sound hG x1 y1 x2 y2 u x1' y1' x2' y2' u' hdi1 hdi2
      w.unlocks source cur hu hsrc0
    exact checkExprs_sound hG x1 y1 x2 y2 u x1' y1' x2' y2' u' cur hcur0 target w.exprs hok

lemma H_le_of_finer_partition {Ω α β : Type*} [Fintype Ω] (μ : FinProb Ω)
    (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, 0 < μ.p ω₁ → 0 < μ.p ω₂ → g ω₁ = g ω₂ → f ω₁ = f ω₂) :
    H μ f ≤ H μ g := by
  let φ : β → Option α := fun b =>
    if hex : ∃ ω, 0 < μ.p ω ∧ g ω = b then some (f (Classical.choose hex)) else none
  have hpart : H μ f = H μ (φ ∘ g) := by
    apply H_eq_of_same_partition
    intro ω₁ ω₂ h1 h2
    have hex1 : ∃ ω, 0 < μ.p ω ∧ g ω = g ω₁ := ⟨ω₁, h1, rfl⟩
    have hex2 : ∃ ω, 0 < μ.p ω ∧ g ω = g ω₂ := ⟨ω₂, h2, rfl⟩
    have hφ1 : φ (g ω₁) = some (f ω₁) := by
      dsimp only [φ]; simp only [hex1, ↓reduceDIte]
      have hsp := Classical.choose_spec hex1
      exact congrArg some (h _ _ hsp.1 h1 hsp.2)
    have hφ2 : φ (g ω₂) = some (f ω₂) := by
      dsimp only [φ]; simp only [hex2, ↓reduceDIte]
      have hsp := Classical.choose_spec hex2
      exact congrArg some (h _ _ hsp.1 h2 hsp.2)
    simp [Function.comp, hφ1, hφ2]
  rw [hpart]
  exact H_comp_le μ g φ

def cutEv {G Ω₁ Ω_U : Type*} [AddCommGroup G] (X Y : Ω₁ → G) (U : Ω_U → G)
    (rows : List Vec5) (ω : (Ω₁ × Ω₁) × Ω_U) : List G :=
  evalSub rows (X ω.1.1) (Y ω.1.1) (X ω.1.2) (Y ω.1.2) (U ω.2)

lemma pos_triple {Ω₁ Ω_U : Type*} [Fintype Ω₁] [Fintype Ω_U]
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (ω : (Ω₁ × Ω₁) × Ω_U)
    (hω : 0 < ((ν.prod ν).prod μ_U).p ω) :
    0 < ν.p ω.1.1 ∧ 0 < ν.p ω.1.2 ∧ 0 < μ_U.p ω.2 := by
  obtain ⟨h12, h3⟩ := pos_of_prod_pos (ν.prod ν) μ_U hω
  obtain ⟨h1, h2⟩ := pos_of_prod_pos ν ν h12
  exact ⟨h1, h2, h3⟩

lemma wit_H_le {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    {allowDiv2 : Bool} (hG : GroupCond G allowDiv2)
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (hdi : ∀ ω₁ ω₂, 0 < ν.p ω₁ → 0 < ν.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ →
      X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂)
    (tgt src : List Vec5) (w : Witness) (hw : checkWitness allowDiv2 tgt src w = true) :
    H ((ν.prod ν).prod μ_U) (cutEv X Y U tgt) ≤ H ((ν.prod ν).prod μ_U) (cutEv X Y U src) := by
  apply H_le_of_finer_partition; intro ω₁ ω₂ h1 h2 hsrc
  obtain ⟨h1a, h1b, _⟩ := pos_triple ν μ_U ω₁ h1
  obtain ⟨h2a, h2b, _⟩ := pos_triple ν μ_U ω₂ h2
  exact checkWitness_sound hG _ _ _ _ _ _ _ _ _ _
    (hdi ω₁.1.1 ω₂.1.1 h1a h2a) (hdi ω₁.1.2 ω₂.1.2 h1b h2b) tgt src w hw hsrc

lemma wit_H_eq {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    {allowDiv2 : Bool} (hG : GroupCond G allowDiv2)
    (ν : FinProb Ω₁) (μ_U : FinProb Ω_U) (X Y : Ω₁ → G) (U : Ω_U → G)
    (hdi : ∀ ω₁ ω₂, 0 < ν.p ω₁ → 0 < ν.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ →
      X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂)
    (r₁ r₂ : List Vec5) (wf wb : Witness)
    (hf : checkWitness allowDiv2 r₁ r₂ wf = true)
    (hb : checkWitness allowDiv2 r₂ r₁ wb = true) :
    H ((ν.prod ν).prod μ_U) (cutEv X Y U r₁) = H ((ν.prod ν).prod μ_U) (cutEv X Y U r₂) :=
  le_antisymm (wit_H_le hG ν μ_U X Y U hdi r₁ r₂ wf hf)
    (wit_H_le hG ν μ_U X Y U hdi r₂ r₁ wb hb)

lemma list_sum_nonpos (l : List ℝ) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    linarith

lemma list_map_neg_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

lemma list_map_mul_neg_sum {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => -(c * f x)).sum = -c * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

end CertChecker

end C3aGHR
