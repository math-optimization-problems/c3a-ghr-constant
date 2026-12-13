module

public import Mathlib.Tactic


@[expose] public section

namespace C3aGHR

namespace NonShannon

structure CopyStepSpec where
  oldMask : Nat
  overMask : Nat
  pairs : List (Nat × Nat)
  deriving DecidableEq, Repr

structure CopyTowerCert where
  steps : List CopyStepSpec
  scale : Nat
  subs : List (Nat × Nat × Nat × Int)
  cis : List (Nat × Int)
  eqlaws : List (Nat × Nat × Nat × Int)
  target : List (Nat × Int)
  deriving DecidableEq, Repr

def mapBackMask (st : CopyStepSpec) (m : Nat) : Option Nat :=
  let newMask := st.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0
  if (m &&& (st.overMask ||| newMask)) != m then none
  else
    let base := m &&& st.overMask
    let mapped := st.pairs.foldl (fun acc p =>
      if (m &&& (1 <<< p.1)) != 0 then acc ||| (1 <<< p.2) else acc) base
    some mapped

structure PagedLinForm where
  blocks : List (Nat × List (Nat × Int))

namespace PagedLinForm

def zero : PagedLinForm := ⟨[]⟩
def empty : PagedLinForm := ⟨[]⟩

def mergeTermsGo (i : Nat) (a : Int) (xs' : List (Nat × Int))
    (cont : List (Nat × Int) → List (Nat × Int)) : List (Nat × Int) → List (Nat × Int)
  | [] => (i, a) :: xs'
  | (j, b) :: ys' =>
      if i < j then (i, a) :: cont ((j, b) :: ys')
      else if j < i then (j, b) :: mergeTermsGo i a xs' cont ys'
      else if (a + b) == 0 then cont ys'
      else (i, a + b) :: cont ys'

def mergeTerms : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys
  | (i, a) :: xs', ys => mergeTermsGo i a xs' (mergeTerms xs') ys

def mergeBlocksGo (bi : Nat) (t1 : List (Nat × Int)) (xs' : List (Nat × List (Nat × Int)))
    (cont : List (Nat × List (Nat × Int)) → List (Nat × List (Nat × Int))) :
    List (Nat × List (Nat × Int)) → List (Nat × List (Nat × Int))
  | [] => (bi, t1) :: xs'
  | (bj, t2) :: ys' =>
      if bi < bj then (bi, t1) :: cont ((bj, t2) :: ys')
      else if bj < bi then (bj, t2) :: mergeBlocksGo bi t1 xs' cont ys'
      else
        match mergeTerms t1 t2 with
        | [] => cont ys'
        | tm => (bi, tm) :: cont ys'

def mergeBlocks :
    List (Nat × List (Nat × Int)) → List (Nat × List (Nat × Int)) → List (Nat × List (Nat × Int))
  | [], ys => ys
  | (bi, t1) :: xs', ys => mergeBlocksGo bi t1 xs' (mergeBlocks xs') ys

def merge (t₁ t₂ : PagedLinForm) : PagedLinForm := ⟨mergeBlocks t₁.blocks t₂.blocks⟩

def add (t : PagedLinForm) (idx : Nat) (v : Int) : PagedLinForm :=
  if v == 0 then t else t.merge ⟨[(idx / 32, [(idx, v)])]⟩

def neg (t : PagedLinForm) : PagedLinForm :=
  ⟨t.blocks.map fun b => (b.1, b.2.map fun p => (p.1, -p.2))⟩

def allZero (t : PagedLinForm) : Bool :=
  t.blocks.all fun b => b.2.all fun p => p.2 == 0

noncomputable def evalTerms (ts : List (Nat × Int)) (f : Nat → ℝ) : ℝ :=
  (ts.map fun p => (p.2 : ℝ) * f p.1).sum

noncomputable def evalBlocks (bs : List (Nat × List (Nat × Int))) (f : Nat → ℝ) : ℝ :=
  (bs.map fun b => evalTerms b.2 f).sum

noncomputable def eval (t : PagedLinForm) (f : Nat → ℝ) : ℝ := evalBlocks t.blocks f

theorem eval_zero (f : Nat → ℝ) : PagedLinForm.zero.eval f = 0 := rfl

private lemma evalTerms_allZero (ts : List (Nat × Int)) (f : Nat → ℝ)
    (h : (ts.all fun p => p.2 == 0) = true) : evalTerms ts f = 0 := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [evalTerms, List.map_cons, List.sum_cons, h.1, Int.cast_zero, zero_mul, zero_add]
      exact ih h.2

theorem eval_allZero (t : PagedLinForm) (f : Nat → ℝ) (h : t.allZero = true) :
    t.eval f = 0 := by
  rcases t with ⟨bs⟩; unfold allZero at h; unfold eval evalBlocks
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, List.sum_cons, evalTerms_allZero b.2 f h.1, zero_add]
      exact ih h.2

private lemma evalTerms_cons (p : Nat × Int) (ts : List (Nat × Int)) (f : Nat → ℝ) :
    evalTerms (p :: ts) f = (p.2 : ℝ) * f p.1 + evalTerms ts f := rfl

private lemma evalBlocks_cons (b : Nat × List (Nat × Int))
    (bs : List (Nat × List (Nat × Int))) (f : Nat → ℝ) :
    evalBlocks (b :: bs) f = evalTerms b.2 f + evalBlocks bs f := rfl

private theorem evalTerms_mergeTermsGo (i : Nat) (a : Int) (xs' : List (Nat × Int))
    (cont : List (Nat × Int) → List (Nat × Int)) (f : Nat → ℝ)
    (hcont : ∀ ys, evalTerms (cont ys) f = evalTerms xs' f + evalTerms ys f) :
    ∀ ys, evalTerms (mergeTermsGo i a xs' cont ys) f = (a : ℝ) * f i + evalTerms xs' f + evalTerms ys f
  | [] => by simp [mergeTermsGo, evalTerms]
  | (j, b) :: ys' => by
      unfold mergeTermsGo
      by_cases h1 : i < j
      · simp only [h1, ↓reduceIte, evalTerms_cons]; rw [hcont ((j, b) :: ys'), evalTerms_cons]; ring
      · by_cases h2 : j < i
        · simp only [h1, h2, ↓reduceIte, evalTerms_cons]
          rw [evalTerms_mergeTermsGo i a xs' cont f hcont ys']; ring
        · have hij : i = j := by omega
          subst hij
          by_cases h3 : (a + b == 0) = true
          · simp only [h1, h3, ↓reduceIte]
            have hsR : (a : ℝ) + (b : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h3
            rw [hcont ys', evalTerms_cons]; linear_combination -(f i * hsR)
          · have h3f : (a + b == 0) = false := Bool.eq_false_iff.mpr h3
            simp only [h1, h3f, Bool.false_eq_true, ↓reduceIte, evalTerms_cons]
            rw [hcont ys']; push_cast; ring

private theorem evalTerms_mergeTerms (xs ys : List (Nat × Int)) (f : Nat → ℝ) :
    evalTerms (mergeTerms xs ys) f = evalTerms xs f + evalTerms ys f := by
  induction xs generalizing ys with
  | nil => simp [mergeTerms, evalTerms]
  | cons p xs' ih =>
      rcases p with ⟨i, a⟩; unfold mergeTerms
      rw [evalTerms_mergeTermsGo i a xs' (mergeTerms xs') f ih ys, evalTerms_cons]

private theorem evalBlocks_mergeBlocksGo (bi : Nat) (t1 : List (Nat × Int))
    (xs' : List (Nat × List (Nat × Int)))
    (cont : List (Nat × List (Nat × Int)) → List (Nat × List (Nat × Int))) (f : Nat → ℝ)
    (hcont : ∀ ys, evalBlocks (cont ys) f = evalBlocks xs' f + evalBlocks ys f) :
    ∀ ys, evalBlocks (mergeBlocksGo bi t1 xs' cont ys) f = evalTerms t1 f + evalBlocks xs' f + evalBlocks ys f
  | [] => by simp [mergeBlocksGo, evalBlocks]
  | (bj, t2) :: ys' => by
      unfold mergeBlocksGo
      by_cases h1 : bi < bj
      · simp only [h1, ↓reduceIte, evalBlocks_cons]; rw [hcont ((bj, t2) :: ys'), evalBlocks_cons]; ring
      · by_cases h2 : bj < bi
        · simp only [h1, h2, ↓reduceIte, evalBlocks_cons]
          rw [evalBlocks_mergeBlocksGo bi t1 xs' cont f hcont ys']; ring
        · simp only [h1, h2, ↓reduceIte]
          cases hmt : mergeTerms t1 t2 with
          | nil =>
              have hsum0 : evalTerms t1 f + evalTerms t2 f = 0 := by
                rw [← evalTerms_mergeTerms t1 t2 f, hmt]; rfl
              rw [hcont ys', evalBlocks_cons]; linarith
          | cons p rest =>
              have hsum : evalTerms (p :: rest) f = evalTerms t1 f + evalTerms t2 f := by
                rw [← hmt]; exact evalTerms_mergeTerms t1 t2 f
              rw [evalBlocks_cons, evalBlocks_cons, hsum, hcont ys']; ring

private theorem evalBlocks_mergeBlocks
    (xs ys : List (Nat × List (Nat × Int))) (f : Nat → ℝ) :
    evalBlocks (mergeBlocks xs ys) f = evalBlocks xs f + evalBlocks ys f := by
  induction xs generalizing ys with
  | nil => simp [mergeBlocks, evalBlocks]
  | cons b xs' ih =>
      rcases b with ⟨bi, t1⟩; unfold mergeBlocks
      rw [evalBlocks_mergeBlocksGo bi t1 xs' (mergeBlocks xs') f ih ys, evalBlocks_cons]

theorem eval_merge (t₁ t₂ : PagedLinForm) (f : Nat → ℝ) :
    (t₁.merge t₂).eval f = t₁.eval f + t₂.eval f := evalBlocks_mergeBlocks t₁.blocks t₂.blocks f

theorem eval_add {P : Prop} (t : PagedLinForm) (idx : Nat) (v : Int) (f : Nat → ℝ) (_ : P) :
    (t.add idx v).eval f = t.eval f + (v : ℝ) * f idx := by
  unfold add; by_cases hv : v = 0
  · subst hv; simp
  · have hcond : (v == 0) = false := by simp [hv]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, eval_merge]; simp [eval, evalBlocks, evalTerms]

private lemma evalTerms_neg (ts : List (Nat × Int)) (f : Nat → ℝ) :
    evalTerms (ts.map fun p => (p.1, -p.2)) f = -evalTerms ts f := by
  induction ts with
  | nil => simp [evalTerms]
  | cons p rest ih => simp only [evalTerms, List.map_cons, List.sum_cons, Int.cast_neg] at ih ⊢; rw [ih]; ring

theorem eval_neg (t : PagedLinForm) (f : Nat → ℝ) : t.neg.eval f = -t.eval f := by
  rcases t with ⟨bs⟩; unfold neg eval evalBlocks
  induction bs with
  | nil => simp
  | cons b rest ih => simp only [List.map_cons, List.sum_cons, evalTerms_neg] at ih ⊢; rw [ih]; ring

def mergeStep : List PagedLinForm → List PagedLinForm
  | [] => []
  | [t] => [t]
  | t₁ :: t₂ :: ts => t₁.merge t₂ :: mergeStep ts

theorem eval_mergeStep (ts : List PagedLinForm) (f : Nat → ℝ) :
    ((mergeStep ts).map (·.eval f)).sum = (ts.map (·.eval f)).sum := by
  match ts with
  | [] => rfl
  | [_] => rfl
  | t₁ :: t₂ :: rest =>
    simp only [mergeStep, List.map_cons, List.sum_cons, eval_merge]
    rw [eval_mergeStep rest f]; ring

def mergeAll : Nat → List PagedLinForm → PagedLinForm
  | _, [] => .zero
  | _, [t] => t
  | 0, t :: ts => ts.foldl merge t
  | k + 1, ts => mergeAll k (mergeStep ts)

theorem eval_mergeAll (fuel : Nat) (ts : List PagedLinForm) (f : Nat → ℝ) :
    (mergeAll fuel ts).eval f = (ts.map (·.eval f)).sum := by
  induction fuel generalizing ts with
  | zero =>
    cases ts with
    | nil => simp [mergeAll, eval_zero]
    | cons t rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons t₂ rest' =>
        simp only [mergeAll]
        have hfold : ∀ (l : List PagedLinForm) (acc : PagedLinForm),
            (l.foldl merge acc).eval f = acc.eval f + (l.map (·.eval f)).sum := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih (acc.merge x), eval_merge]; ring
        simp only [List.map_cons, List.sum_cons]; rw [hfold (t₂ :: rest') t]
        simp only [List.map_cons, List.sum_cons]
  | succ k ih =>
    cases ts with
    | nil => simp [mergeAll, eval_zero]
    | cons t rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons t₂ rest' => simp only [mergeAll]; rw [ih (mergeStep (t :: t₂ :: rest')), eval_mergeStep]

end PagedLinForm

def natListNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && natListNodup xs

def addAt256 (t : PagedLinForm) (m : Nat) (v : Int) : PagedLinForm :=
  if m == 0 then t else t.add m v

def checkCopyStep (st : CopyStepSpec) : Bool :=
  st.oldMask < 256 &&
  (st.overMask &&& st.oldMask) == st.overMask &&
  st.pairs.all (fun p => p.1 < 8 && p.2 < 8 &&
    (st.oldMask &&& (1 <<< p.1)) == 0 && (st.oldMask &&& (1 <<< p.2)) != 0) &&
  natListNodup (st.pairs.map Prod.fst)

def ctSubsOk (cert : CopyTowerCert) : Bool :=
  cert.subs.all (fun t => t.1 < 256 && t.2.1 < 256 && t.2.2.1 < 256 && 0 ≤ t.2.2.2)

def ctTargetOk (cert : CopyTowerCert) : Bool :=
  cert.target.all (fun t => 1 ≤ t.1 && t.1 < 16)

def ctCisOk (cert : CopyTowerCert) : Bool :=
  cert.cis.all (fun t => t.1 < cert.steps.length)

def ctEqlawsOk (cert : CopyTowerCert) : Bool :=
  cert.eqlaws.all (fun t =>
    match cert.steps[t.1]? with
    | none => false
    | some st => t.2.1 < 256 && t.2.2.1 < 256 && mapBackMask st t.2.1 == some t.2.2.1)

def ctSubForm (t : Nat × Nat × Nat × Int) : PagedLinForm :=
  let x := t.1; let y := t.2.1; let z := t.2.2.1; let w := t.2.2.2
  addAt256 (addAt256 (addAt256 (addAt256 PagedLinForm.zero (x ||| z) w) (y ||| z) w)
    (x ||| y ||| z) (-w)) z (-w)

def ctCiForm (steps : List CopyStepSpec) (t : Nat × Int) : PagedLinForm :=
  match steps[t.1]? with
  | none => PagedLinForm.zero
  | some st =>
    let newMask := st.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0
    let w := t.2
    addAt256 (addAt256 (addAt256 (addAt256 PagedLinForm.zero st.oldMask w)
      (newMask ||| st.overMask) w) (st.oldMask ||| newMask) (-w)) st.overMask (-w)

def ctEqForm (t : Nat × Nat × Nat × Int) : PagedLinForm :=
  addAt256 (addAt256 PagedLinForm.zero t.2.1 t.2.2.2) t.2.2.1 (-t.2.2.2)

def ctTarForm (sc : Nat) (t : Nat × Int) : PagedLinForm :=
  addAt256 PagedLinForm.zero t.1 (-(Int.ofNat sc * t.2))

def verifyCopyTower (cert : CopyTowerCert) : Bool :=
  if cert.scale == 0 then false
  else if !cert.steps.all checkCopyStep then false
  else if !ctSubsOk cert then false
  else if !ctTargetOk cert then false
  else if !(ctCisOk cert && ctEqlawsOk cert) then false
  else
    let t1 := PagedLinForm.mergeAll 8 (cert.subs.map ctSubForm)
    let t2 := PagedLinForm.mergeAll 8 (cert.cis.map (ctCiForm cert.steps))
    let t3 := PagedLinForm.mergeAll 8 (cert.eqlaws.map ctEqForm)
    let t4 := PagedLinForm.mergeAll 8 (cert.target.map (ctTarForm cert.scale))
    (((t1.merge t2).merge t3).merge t4).allZero

end NonShannon

end C3aGHR
