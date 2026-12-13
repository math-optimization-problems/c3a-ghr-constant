module

public import SumDiffUpperBound.WitnessAlgebra
public import SumDiffUpperBound.NonShannonInequalities


@[expose] public section

open scoped Classical Pointwise

namespace C3aGHR

namespace CertChecker

open FinProb NonShannon

structure SubspaceTable where
  pages : List (List (List Vec5))

namespace SubspaceTable

def get (tbl : SubspaceTable) (idx : Nat) : List Vec5 :=
  (tbl.pages.getD (idx / 16) []).getD (idx % 16) []

def chunk16 : Nat → List (List Vec5) → List (List (List Vec5))
  | _, [] => []
  | 0, xs => [xs]
  | fuel + 1, xs => xs.take 16 :: chunk16 fuel (xs.drop 16)

def ofList (xs : List (List Vec5)) : SubspaceTable :=
  ⟨chunk16 16 xs⟩

end SubspaceTable

def canonicalAnchor (k : Nat) : List Vec5 :=
  match k with
  | 0  => [(1, 0, 0, 0, 0), (0, 1, 0, 0, 0)]
  | 1  => [(1, 0, 0, 0, 0)]
  | 2  => [(0, 1, 0, 0, 0)]
  | 3  => [(1, 0, 1, 0, 0)]
  | 4  => [(1, 0, 0, 1, 0)]
  | 5  => [(0, 1, 0, 1, 0)]
  | 6  => [(0, 0, 0, 0, 1)]
  | 7  => [(1, 0, 0, 0, 1)]
  | 8  => [(0, 1, 0, 0, 1)]
  | 9  => [(1, 0, 1, 0, 1)]
  | 10 => [(1, 0, 0, 1, 1)]
  | _  => [(0, 1, 0, 1, 1)]

def supportTarget (sid : Nat) : List Vec5 :=
  match sid with
  | 0 => [(1, 1, 0, 0, 0)]
  | 1 => [(0, 0, 1, 1, 0)]
  | 2 => [(1, 0, 0, 1, 0)]
  | _ => [(0, 1, 1, 0, 0)]

def swapVec5 (v : Vec5) : Vec5 :=
  (v.2.2.1, v.2.2.2.1, v.1, v.2.1, v.2.2.2.2)

def subBlockMask (rows : List Vec5) : Nat :=
  rows.foldl (fun acc v =>
    let b0 := if v.1 != 0 || v.2.1 != 0 then 1 else 0
    let b1 := if v.2.2.1 != 0 || v.2.2.2.1 != 0 then 2 else 0
    let b2 := if v.2.2.2.2 != 0 then 4 else 0
    acc ||| b0 ||| b1 ||| b2) 0

def joinMask4 (a b c d : List Vec5) (m : Nat) : List Vec5 :=
  (if m.testBit 0 then a else []) ++ (if m.testBit 1 then b else []) ++
  (if m.testBit 2 then c else []) ++ (if m.testBit 3 then d else [])

def joinMask5 (a b c d z : List Vec5) (m : Nat) : List Vec5 :=
  (if m % 2 == 1 then a else []) ++ (if (m / 2) % 2 == 1 then b else []) ++
  (if (m / 4) % 2 == 1 then c else []) ++ (if (m / 8) % 2 == 1 then d else []) ++
  (if (m / 16) % 2 == 1 then z else [])

inductive UbRow
  | support (w : Int) (u : Nat) (supId : Nat) (wit : Witness)
  | mono (w : Int) (us ub : Nat) (wit : Witness)
  | submod (w : Int) (ui uj us um : Nat) (wJoin wMi wMj : Witness)
  | ns4_dfz7 (w : Int) (v0 v1 v2 v3 : Nat) (masks : List (Nat × Int × Nat × Witness × Witness))
  | ns5 (w : Int) (fam : NS5Kind) (k : Nat) (v0 v1 v2 v3 v4 : Nat)
      (masks : List (Nat × Int × Nat × Witness × Witness))

inductive EqRow
  | zero (w : Int) (u : Nat)
  | swap (w : Int) (a b : Nat) (wf wb : Witness)
  | indep (w : Int) (j a b : Nat) (wf wb : Witness)

structure CutCert where
  allowDiv2 : Bool
  subs : SubspaceTable
  anchorWits : List (Witness × Witness)
  yAnc : List Int
  rhsS : Int
  ubRows : List UbRow
  eqRows : List EqRow
  drops : List (Nat × Int)
  absorbs : List (Nat × Int)

def checkAnchors (allowDiv2 : Bool) (subs : SubspaceTable) (ws : List (Witness × Witness)) : Bool :=
  ws.length == 12 &&
  (List.range 12).all fun k =>
    match ws[k]? with
    | none => false
    | some (wf, wb) =>
      checkWitness allowDiv2 (subs.get k) (canonicalAnchor k) wf &&
      checkWitness allowDiv2 (canonicalAnchor k) (subs.get k) wb

def checkUbRow (allowDiv2 : Bool) (subs : SubspaceTable) : UbRow → Bool
  | .support w u sid wit =>
    0 < w && u < 256 && sid < 4 && checkWitness allowDiv2 (subs.get u) (supportTarget sid) wit
  | .mono w us ub wit =>
    0 < w && us < 256 && ub < 256 && checkWitness allowDiv2 (subs.get us) (subs.get ub) wit
  | .submod w ui uj us um wj wmi wmj =>
    0 < w && ui < 256 && uj < 256 && us < 256 && um < 256 &&
    checkWitness allowDiv2 (subs.get us) (subs.get ui ++ subs.get uj) wj &&
    checkWitness allowDiv2 (subs.get um) (subs.get ui) wmi &&
    checkWitness allowDiv2 (subs.get um) (subs.get uj) wmj
  | .ns4_dfz7 w v0 v1 v2 v3 masks =>
    0 < w && v0 < 256 && v1 < 256 && v2 < 256 && v3 < 256 &&
    masks.all (fun t =>
      let m := t.1; let u := t.2.2.1; let wf := t.2.2.2.1; let wb := t.2.2.2.2
      1 ≤ m && m < 16 && u < 256 &&
      let joined := joinMask4 (subs.get v0) (subs.get v1) (subs.get v2) (subs.get v3) m
      checkWitness allowDiv2 (subs.get u) joined wf &&
      checkWitness allowDiv2 joined (subs.get u) wb) &&
    (dfz7Tree.merge (PagedLinForm.mergeAll 6 (masks.map fun t => PagedLinForm.zero.add t.1 (-t.2.1)))).allZero
  | .ns5 w fam k v0 v1 v2 v3 v4 masks =>
    0 < w && v0 < 256 && v1 < 256 && v2 < 256 && v3 < 256 && v4 < 256 &&
    masks.all (fun t =>
      let m := t.1; let u := t.2.2.1; let wf := t.2.2.2.1; let wb := t.2.2.2.2
      1 ≤ m && m < 32 && u < 256 &&
      let joined := joinMask5 (subs.get v0) (subs.get v1) (subs.get v2) (subs.get v3) (subs.get v4) m
      checkWitness allowDiv2 (subs.get u) joined wf &&
      checkWitness allowDiv2 joined (subs.get u) wb) &&
    ((ns5Tree fam k).merge (PagedLinForm.mergeAll 6 (masks.map fun t => PagedLinForm.zero.add t.1 (-t.2.1)))).allZero

def checkEqRow (allowDiv2 : Bool) (subs : SubspaceTable) : EqRow → Bool
  | .zero _ u => u < 256 && (subs.get u).isEmpty
  | .swap _ a b wf wb =>
    a < 256 && b < 256 &&
    let sa := (subs.get a).map swapVec5
    checkWitness allowDiv2 (subs.get b) sa wf &&
    checkWitness allowDiv2 sa (subs.get b) wb
  | .indep _ j a b wf wb =>
    j < 256 && a < 256 && b < 256 &&
    (subBlockMask (subs.get a) &&& subBlockMask (subs.get b)) == 0 &&
    let joined := subs.get a ++ subs.get b
    checkWitness allowDiv2 (subs.get j) joined wf &&
    checkWitness allowDiv2 joined (subs.get j) wb

def ubRowTree : UbRow → PagedLinForm
  | .support w u _ _ => PagedLinForm.zero.add u w
  | .mono w us ub _ => (PagedLinForm.zero.add us w).add ub (-w)
  | .submod w ui uj us um _ _ _ =>
    (((PagedLinForm.zero.add us w).add um w).add ui (-w)).add uj (-w)
  | .ns4_dfz7 w _ _ _ _ masks =>
    PagedLinForm.mergeAll 6 (masks.map fun t => PagedLinForm.zero.add t.2.2.1 (-(w * t.2.1)))
  | .ns5 w _ _ _ _ _ _ _ masks =>
    PagedLinForm.mergeAll 6 (masks.map fun t => PagedLinForm.zero.add t.2.2.1 (-(w * t.2.1)))

def eqRowTree : EqRow → PagedLinForm
  | .zero w u => PagedLinForm.zero.add u w
  | .swap w a b _ _ => (PagedLinForm.zero.add a w).add b (-w)
  | .indep w j a b _ _ => ((PagedLinForm.zero.add j w).add a (-w)).add b (-w)

def ubRowRhs : UbRow → Int
  | .support w _ _ _ => w
  | _ => 0

def verifyCut (c : CutCert) : Bool :=
  if !(c.yAnc.length == 12) then false
  else if !checkAnchors c.allowDiv2 c.subs c.anchorWits then false
  else if !c.ubRows.all (checkUbRow c.allowDiv2 c.subs) then false
  else if !c.eqRows.all (checkEqRow c.allowDiv2 c.subs) then false
  else if !c.drops.all (fun p => p.1 < 256 && 0 < p.2) then false
  else if !c.absorbs.all (fun p => p.1 < 256 && 0 < p.2) then false
  else if !((c.ubRows.map ubRowRhs).sum == c.rhsS) then false
  else
    let tUb := PagedLinForm.mergeAll 9 (c.ubRows.map ubRowTree)
    let tEq := PagedLinForm.mergeAll 9 (c.eqRows.map eqRowTree)
    let tDr := PagedLinForm.mergeAll 8 (c.drops.map fun p => PagedLinForm.zero.add p.1 (-p.2))
    let tAb := PagedLinForm.mergeAll 8 (c.absorbs.map fun p =>
      ((PagedLinForm.zero.add p.1 p.2).add 0 (-(2 * p.2))).add 6 (-p.2))
    let tAnc := PagedLinForm.mergeAll 5 ((List.range 12).map fun k =>
      match c.yAnc[k]? with
      | none => PagedLinForm.zero
      | some v => PagedLinForm.zero.add k (-v))
    ((((tUb.merge tEq).merge tDr).merge tAb).merge tAnc).allZero

lemma joinMask4_eq {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (μ : FinProb ((Ω₁ × Ω₁) × Ω_U)) (X Y : Ω₁ → G) (U : Ω_U → G) (a b c d : List Vec5) (m : Nat) :
    h4 μ (cutEv X Y U a) (cutEv X Y U b) (cutEv X Y U c) (cutEv X Y U d) m =
      H μ (cutEv X Y U (joinMask4 a b c d m)) := by
  apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
  simp only [sel4, Prod.mk.injEq, joinMask4]
  have hopt : ∀ (k : Bool) (l : List Vec5),
      ((if k = true then some (cutEv X Y U l ω₁) else none) =
       (if k = true then some (cutEv X Y U l ω₂) else none)) ↔
      (cutEv X Y U (if k = true then l else []) ω₁ = cutEv X Y U (if k = true then l else []) ω₂) := by
    intro k l; cases k <;> simp [cutEv, evalSub]
  rw [hopt, hopt, hopt, hopt]
  simp only [cutEv, evalSub, List.map_append]; constructor
  · rintro ⟨e0, e1, e2, e3⟩; rw [e0, e1, e2, e3]
  · intro hc
    have h1 := List.append_inj hc (by simp); have h2 := List.append_inj h1.1 (by simp)
    have h3 := List.append_inj h2.1 (by simp); exact ⟨h3.1, h3.2, h2.2, h1.2⟩

lemma joinMask5_eq {G Ω₁ Ω_U : Type*} [AddCommGroup G] [Fintype Ω₁] [Fintype Ω_U]
    (μ : FinProb ((Ω₁ × Ω₁) × Ω_U)) (X Y : Ω₁ → G) (U : Ω_U → G)
    (a b c d z : List Vec5) (m : Nat) :
    h5 μ (cutEv X Y U a) (cutEv X Y U b) (cutEv X Y U c) (cutEv X Y U d) (cutEv X Y U z) m =
      H μ (cutEv X Y U (joinMask5 a b c d z m)) := by
  apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
  simp only [sel5, Prod.mk.injEq, joinMask5]
  have hopt : ∀ (n : Nat) (l : List Vec5),
      ((if n = 1 then some (cutEv X Y U l ω₁) else none) =
       (if n = 1 then some (cutEv X Y U l ω₂) else none)) ↔
      (cutEv X Y U (if (n == 1) = true then l else []) ω₁ =
       cutEv X Y U (if (n == 1) = true then l else []) ω₂) := by
    intro n l; by_cases hn : n = 1 <;> simp [hn, cutEv, evalSub]
  rw [hopt, hopt, hopt, hopt, hopt]
  simp only [cutEv, evalSub, List.map_append]; constructor
  · rintro ⟨e0, e1, e2, e3, e4⟩; rw [e0, e1, e2, e3, e4]
  · intro hc
    have h1 := List.append_inj hc (by simp); have h2 := List.append_inj h1.1 (by simp)
    have h3 := List.append_inj h2.1 (by simp); have h4' := List.append_inj h3.1 (by simp)
    exact ⟨h4'.1, h4'.2, h3.2, h2.2, h1.2⟩

def gridSlot (i j : Nat) : Nat :=
  1 + (if i ≤ j then i * 31 + j else j * 31 + i)

def gridAnchorSlot (k si sj : Nat) : Nat :=
  match k with
  | 0  => 0 | 1  => gridSlot 1 0 | 2  => gridSlot 0 1 | 3  => gridSlot 2 0
  | 4  => gridSlot 1 1 | 5  => gridSlot 0 2 | 6  => gridSlot si sj | 7  => gridSlot (si + 1) sj
  | 8  => gridSlot si (sj + 1) | 9  => gridSlot (si + 2) sj | 10 => gridSlot (si + 1) (sj + 1)
  | _  => gridSlot si (sj + 2)

inductive MasterRow
  | g11_le_S (w : Int) | mono_i (w : Int) (i j : Nat) | mono_j (w : Int) (i j : Nat)
  | conc_i (w : Int) (i j : Nat) | conc_j (w : Int) (i j : Nat)
  | link (w : Int) (i j : Nat) | madiman2d (w : Int) (i j : Nat) | ucut (w : Int) (cid si sj : Nat)

structure MasterCert where
  allowDiv2 : Bool
  denomSub : Int
  P_int : Int
  Q_int : Int
  cuts : List CutCert
  rows : List MasterRow
  drops : List (Nat × Nat × Int)
  absorbs : List (Nat × Nat × Int)

def checkMasterRow (nCuts : Nat) : MasterRow → Bool
  | .g11_le_S w => 0 < w
  | .mono_i w i j => 0 < w && i < 30 && j < 31 | .mono_j w i j => 0 < w && i < 31 && j < 30
  | .conc_i w i j => 0 < w && i < 29 && j < 31 | .conc_j w i j => 0 < w && i < 31 && j < 29
  | .link w i j => 0 < w && i < 30 && j < 30 | .madiman2d w i j => 0 < w && i < 30 && j < 30
  | .ucut w cid si sj => 0 < w && cid < nCuts && si < 29 && sj < 29

def addGrid10 (t : PagedLinForm) (slot : Nat) (v : Int) : PagedLinForm :=
  if slot == 1 then t else t.add slot v

def masterRowTree (denomSub : Int) (cuts : List CutCert) : MasterRow → PagedLinForm
  | .g11_le_S w => addGrid10 PagedLinForm.zero (gridSlot 1 1) (w * denomSub)
  | .mono_i w i j =>
    addGrid10 (addGrid10 PagedLinForm.zero (gridSlot i j) (w * denomSub)) (gridSlot (i + 1) j) (-(w * denomSub))
  | .mono_j w i j =>
    addGrid10 (addGrid10 PagedLinForm.zero (gridSlot i j) (w * denomSub)) (gridSlot i (j + 1)) (-(w * denomSub))
  | .conc_i w i j =>
    addGrid10 (addGrid10 (addGrid10 PagedLinForm.zero (gridSlot (i + 2) j) (w * denomSub))
      (gridSlot i j) (w * denomSub)) (gridSlot (i + 1) j) (-(2 * w * denomSub))
  | .conc_j w i j =>
    addGrid10 (addGrid10 (addGrid10 PagedLinForm.zero (gridSlot i (j + 2)) (w * denomSub))
      (gridSlot i j) (w * denomSub)) (gridSlot i (j + 1)) (-(2 * w * denomSub))
  | .link w i j =>
    addGrid10 (addGrid10 (addGrid10 (addGrid10 PagedLinForm.zero 0 (w * denomSub))
      (gridSlot i j) (w * denomSub)) (gridSlot (i + 1) j) (-(w * denomSub)))
      (gridSlot i (j + 1)) (-(w * denomSub))
  | .madiman2d w i j =>
    addGrid10 (addGrid10 (addGrid10 (addGrid10 PagedLinForm.zero (gridSlot (i + 1) (j + 1)) (w * denomSub))
      (gridSlot i j) (w * denomSub)) (gridSlot (i + 1) j) (-(w * denomSub)))
      (gridSlot i (j + 1)) (-(w * denomSub))
  | .ucut w cid si sj =>
    match cuts[cid]? with
    | none => PagedLinForm.zero
    | some c => PagedLinForm.mergeAll 5 ((List.range 12).map fun k =>
        addGrid10 PagedLinForm.zero (gridAnchorSlot k si sj) (w * c.yAnc[k]?.getD 0))

def masterRowRhs (denomSub : Int) (cuts : List CutCert) : MasterRow → Int
  | .g11_le_S w => w * denomSub
  | .ucut w cid _ _ => match cuts[cid]? with | none => 0 | some c => w * c.rhsS
  | _ => 0

def verifyMasterGrid (m : MasterCert) : Bool :=
  if !(0 < m.denomSub && 0 < m.P_int && 0 < m.Q_int) then false
  else if !m.cuts.all (fun c => c.allowDiv2 == m.allowDiv2) then false
  else if !m.rows.all (checkMasterRow m.cuts.length) then false
  else if !m.drops.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) then false
  else if !m.absorbs.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) then false
  else
    let rhsRows := (m.rows.map (masterRowRhs m.denomSub m.cuts)).sum
    let rhsAbs := (m.absorbs.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum
    if !(rhsRows + rhsAbs == m.Q_int) then false
    else
      let tRows := PagedLinForm.mergeAll 8 (m.rows.map (masterRowTree m.denomSub m.cuts))
      let tDr := PagedLinForm.mergeAll 7 (m.drops.map fun t =>
        addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) (-t.2.2))
      let tAb := PagedLinForm.mergeAll 7 (m.absorbs.map fun t =>
        addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) t.2.2)
      let tP := PagedLinForm.zero.add 0 (-m.P_int)
      (((tRows.merge tDr).merge tAb).merge tP).allZero

structure MasterValid (m : MasterCert) : Prop where
  hpos_ok : (0 < m.denomSub && 0 < m.P_int && 0 < m.Q_int) = true
  hdiv_ok : m.cuts.all (fun c => c.allowDiv2 == m.allowDiv2) = true
  hrows_ok : m.rows.all (checkMasterRow m.cuts.length) = true
  hdr_ok : m.drops.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) = true
  hab_ok : m.absorbs.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) = true
  hrhs_eq : (m.rows.map (masterRowRhs m.denomSub m.cuts)).sum +
    (m.absorbs.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum = m.Q_int
  htot : ∀ f : Nat → ℝ,
    ((((PagedLinForm.mergeAll 8 (m.rows.map (masterRowTree m.denomSub m.cuts))).merge
       (PagedLinForm.mergeAll 7 (m.drops.map fun t => addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) (-t.2.2)))).merge
      (PagedLinForm.mergeAll 7 (m.absorbs.map fun t => addGrid10 PagedLinForm.zero (gridSlot t.1 t.2.1) t.2.2))).merge
     (PagedLinForm.zero.add 0 (-m.P_int))).eval f = 0

lemma MasterValid.of_verifyMasterGrid {m : MasterCert} (hmaster : verifyMasterGrid m = true) :
    MasterValid m := by
  unfold verifyMasterGrid at hmaster
  have hpos_ok : (0 < m.denomSub && 0 < m.P_int && 0 < m.Q_int) = true := by
    cases h : (0 < m.denomSub && 0 < m.P_int && 0 < m.Q_int) <;> simp [h] at hmaster ⊢
  rw [hpos_ok] at hmaster; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmaster
  have hdiv_ok : m.cuts.all (fun c => c.allowDiv2 == m.allowDiv2) = true := by
    cases h : m.cuts.all (fun c => c.allowDiv2 == m.allowDiv2) <;> simp [h] at hmaster ⊢
  rw [hdiv_ok] at hmaster; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmaster
  have hrows_ok : m.rows.all (checkMasterRow m.cuts.length) = true := by
    cases h : m.rows.all (checkMasterRow m.cuts.length) <;> simp [h] at hmaster ⊢
  rw [hrows_ok] at hmaster; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmaster
  have hdr_ok : m.drops.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) = true := by
    cases h : m.drops.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) <;> simp [h] at hmaster ⊢
  rw [hdr_ok] at hmaster; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmaster
  have hab_ok : m.absorbs.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) = true := by
    cases h : m.absorbs.all (fun t => t.1 < 31 && t.2.1 < 31 && 0 < t.2.2) <;> simp [h] at hmaster ⊢
  rw [hab_ok] at hmaster; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmaster
  have hrhs_eq : (m.rows.map (masterRowRhs m.denomSub m.cuts)).sum +
      (m.absorbs.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum = m.Q_int := by
    cases h : ((m.rows.map (masterRowRhs m.denomSub m.cuts)).sum +
        (m.absorbs.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum == m.Q_int)
    · rw [h] at hmaster; simp at hmaster
    · exact beq_iff_eq.mp h
  have hrhs_b : ((m.rows.map (masterRowRhs m.denomSub m.cuts)).sum +
      (m.absorbs.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum == m.Q_int) = true :=
    beq_iff_eq.mpr hrhs_eq
  rw [hrhs_b] at hmaster; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmaster
  exact ⟨hpos_ok, hdiv_ok, hrows_ok, hdr_ok, hab_ok, hrhs_eq,
    fun f => PagedLinForm.eval_allZero _ f hmaster⟩

end CertChecker

end C3aGHR
