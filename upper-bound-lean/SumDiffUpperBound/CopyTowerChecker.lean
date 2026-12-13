module

public import SumDiffUpperBound.FinProbSpaces
public import SumDiffUpperBound.PagedLinearForm
public import SumDiffUpperBound.MatusAndCsirmaz
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog


@[expose] public section

namespace C3aGHR

namespace NonShannon

open FinProb

section CopyTowerSound

structure MaskEntropy8 (steps : List CopyStepSpec) where
  val : Nat → ℝ
  val_zero : val 0 = 0
  submod : ∀ x y z, x < 256 → y < 256 → z < 256 →
    0 ≤ val (x ||| z) + val (y ||| z) - val (x ||| y ||| z) - val z
  ci : ∀ i (hi : i < steps.length),
    let st := steps[i]
    let newMask := st.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0
    val st.oldMask + val (newMask ||| st.overMask) -
      val (st.oldMask ||| newMask) - val st.overMask = 0
  eqlaw : ∀ i (hi : i < steps.length) (m₁ m₂ : Nat),
    m₁ < 256 → m₂ < 256 → mapBackMask steps[i] m₁ = some m₂ → val m₁ = val m₂

lemma eval_addAt256 (t : PagedLinForm) (v : Nat → ℝ) (hv0 : v 0 = 0)
    (m : Nat) (c : Int) (hm : m < 256) :
    (addAt256 t m c).eval v = t.eval v + (c : ℝ) * v m := by
  unfold addAt256
  by_cases hm0 : m = 0
  · subst hm0; simp [hv0]
  · have hcond : (m == 0) = false := by simp [hm0]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact t.eval_add m c v hm

private lemma ctSteps_bounds {steps : List CopyStepSpec}
    (hst : steps.all checkCopyStep = true) :
    ∀ i (hi : i < steps.length),
      (steps[i].pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0) < 256 ∧
      steps[i].oldMask < 256 ∧ steps[i].overMask < 256 := fun i hi => by
  have hst_i : checkCopyStep steps[i] = true := List.all_eq_true.mp hst _ (List.getElem_mem hi)
  unfold checkCopyStep at hst_i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_i
  obtain ⟨⟨⟨hold, hover⟩, hpairs⟩, _⟩ := hst_i
  have hov_lt : steps[i].overMask < 256 := by
    have hle : (steps[i].overMask &&& steps[i].oldMask) ≤ steps[i].oldMask := Nat.and_le_right
    have heq : (steps[i].overMask &&& steps[i].oldMask) = steps[i].overMask := by simpa using hover
    omega
  have hfold_lt : ∀ (ps : List (Nat × Nat)) (acc : Nat), acc < 256 →
      (ps.all (fun p => p.1 < 8 && p.2 < 8 &&
        (steps[i].oldMask &&& (1 <<< p.1)) == 0 &&
        (steps[i].oldMask &&& (1 <<< p.2)) != 0)) = true →
      ps.foldl (fun a p => a ||| (1 <<< p.1)) acc < 256 := by
    intro ps; induction ps with
    | nil => intro acc hacc _; exact hacc
    | cons p ps' ih =>
      intro acc hacc hp
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
      have hshift : (1 <<< p.1) < 256 := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hp.1.1.1.1
      exact ih (acc ||| (1 <<< p.1)) (Nat.or_lt_two_pow (n := 8) hacc hshift) hp.2
  exact ⟨hfold_lt _ 0 (by omega) hpairs, hold, hov_lt⟩

private lemma ctSubs_nonneg {steps : List CopyStepSpec} (E : MaskEntropy8 steps)
    (subs : List (Nat × Nat × Nat × Int))
    (hs : subs.all (fun t => t.1 < 256 && t.2.1 < 256 && t.2.2.1 < 256 && 0 ≤ t.2.2.2) = true) :
    0 ≤ (PagedLinForm.mergeAll 8 (subs.map ctSubForm)).eval E.val := by
  rw [PagedLinForm.eval_mergeAll, List.map_map]; refine List.sum_nonneg fun r hr => ?_
  rw [List.mem_map] at hr; obtain ⟨t, ht_mem, rfl⟩ := hr
  have ht := List.all_eq_true.mp hs t ht_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hw⟩ := ht
  have hxz := Nat.or_lt_two_pow (n := 8) hx hz
  have hyz := Nat.or_lt_two_pow (n := 8) hy hz
  have hxyz := Nat.or_lt_two_pow (n := 8) (Nat.or_lt_two_pow (n := 8) hx hy) hz
  change 0 ≤ (ctSubForm t).eval E.val; unfold ctSubForm
  rw [eval_addAt256 _ E.val E.val_zero _ _ hz, eval_addAt256 _ E.val E.val_zero _ _ hxyz,
      eval_addAt256 _ E.val E.val_zero _ _ hyz, eval_addAt256 _ E.val E.val_zero _ _ hxz,
      PagedLinForm.eval_zero]
  have hwR : (0 : ℝ) ≤ (t.2.2.2 : ℝ) := by exact_mod_cast hw
  have hmul := mul_nonneg hwR (E.submod t.1 t.2.1 t.2.2.1 hx hy hz)
  push_cast; linarith

private lemma ctCis_zero {steps : List CopyStepSpec} (E : MaskEntropy8 steps)
    (hst : steps.all checkCopyStep = true) (cis : List (Nat × Int))
    (hci : cis.all (fun t => t.1 < steps.length) = true) :
    (PagedLinForm.mergeAll 8 (cis.map (ctCiForm steps))).eval E.val = 0 := by
  rw [PagedLinForm.eval_mergeAll, List.map_map]; refine List.sum_eq_zero fun r hr => ?_
  rw [List.mem_map] at hr; obtain ⟨t, ht_mem, rfl⟩ := hr
  have hi : t.1 < steps.length := by simpa using List.all_eq_true.mp hci t ht_mem
  have hget : steps[t.1]? = some steps[t.1] := List.getElem?_eq_getElem hi
  obtain ⟨hnew, hold, hov⟩ := ctSteps_bounds hst t.1 hi
  let st := steps[t.1]; let newMask := st.pairs.foldl (fun acc p => acc ||| (1 <<< p.1)) 0
  have hno := Nat.or_lt_two_pow (n := 8) hnew hov
  have hon := Nat.or_lt_two_pow (n := 8) hold hnew
  change (ctCiForm steps t).eval E.val = 0; unfold ctCiForm; rw [hget]
  rw [eval_addAt256 _ E.val E.val_zero _ _ hov, eval_addAt256 _ E.val E.val_zero _ _ hon,
      eval_addAt256 _ E.val E.val_zero _ _ hno, eval_addAt256 _ E.val E.val_zero _ _ hold,
      PagedLinForm.eval_zero]
  have hci_i := E.ci t.1 hi
  push_cast
  have : (t.2 : ℝ) * (E.val st.oldMask + E.val (newMask ||| st.overMask) -
      E.val (st.oldMask ||| newMask) - E.val st.overMask) = 0 := by rw [hci_i, mul_zero]
  linarith

private lemma ctEqlaws_zero {steps : List CopyStepSpec} (E : MaskEntropy8 steps)
    (eqlaws : List (Nat × Nat × Nat × Int))
    (heq : eqlaws.all (fun t => match steps[t.1]? with
      | none => false
      | some st => t.2.1 < 256 && t.2.2.1 < 256 && mapBackMask st t.2.1 == some t.2.2.1) = true) :
    (PagedLinForm.mergeAll 8 (eqlaws.map ctEqForm)).eval E.val = 0 := by
  rw [PagedLinForm.eval_mergeAll, List.map_map]; refine List.sum_eq_zero fun r hr => ?_
  rw [List.mem_map] at hr; obtain ⟨t, ht_mem, rfl⟩ := hr
  have ht := List.all_eq_true.mp heq t ht_mem
  cases hopt : steps[t.1]? with
  | none => rw [hopt] at ht; simp at ht
  | some st =>
    rw [hopt] at ht
    have hi : t.1 < steps.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hopt; simp at hopt
    have hst_eq : steps[t.1] = st := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hopt)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨hm1, hm2⟩, hmb⟩ := ht
    have heq_val := E.eqlaw t.1 hi t.2.1 t.2.2.1 hm1 hm2 (hst_eq.symm ▸ hmb)
    change (ctEqForm t).eval E.val = 0; unfold ctEqForm
    rw [eval_addAt256 _ E.val E.val_zero _ _ hm2, eval_addAt256 _ E.val E.val_zero _ _ hm1,
        PagedLinForm.eval_zero, heq_val]
    push_cast; ring

private lemma ctTarget_eval {steps : List CopyStepSpec} (E : MaskEntropy8 steps) (sc : Nat)
    (tar : List (Nat × Int)) (htar : tar.all (fun t => 1 ≤ t.1 && t.1 < 16) = true) :
    (PagedLinForm.mergeAll 8 (tar.map (ctTarForm sc))).eval E.val =
      -(sc : ℝ) * (tar.map (fun t => (t.2 : ℝ) * E.val t.1)).sum := by
  rw [PagedLinForm.eval_mergeAll, List.map_map]
  induction tar with
  | nil => simp
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at htar
    simp only [List.map_cons, List.sum_cons]
    rw [ih htar.2]
    dsimp only [Function.comp_def, ctTarForm]
    rw [eval_addAt256 _ E.val E.val_zero _ _ (by omega : t.1 < 256), PagedLinForm.eval_zero]
    push_cast; rw [Int.ofNat_eq_natCast, Int.cast_natCast]; ring

theorem verifyCopyTower_sound (cert : CopyTowerCert) (hcert : verifyCopyTower cert = true)
    (E : MaskEntropy8 cert.steps) :
    0 ≤ (cert.target.map (fun t => (t.2 : ℝ) * E.val t.1)).sum := by
  unfold verifyCopyTower at hcert
  have hsc : (cert.scale == 0) = false := by cases h : (cert.scale == 0) <;> simp [h] at hcert ⊢
  rw [hsc] at hcert; simp only [Bool.false_eq_true, ↓reduceIte] at hcert
  have hst_ok : cert.steps.all checkCopyStep = true := by
    cases h : cert.steps.all checkCopyStep <;> simp [h] at hcert ⊢
  rw [hst_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have hs_ok : ctSubsOk cert = true := by
    cases h : ctSubsOk cert <;> simp [h] at hcert ⊢
  rw [hs_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have htar_ok : ctTargetOk cert = true := by
    cases h : ctTargetOk cert <;> simp [h] at hcert ⊢
  rw [htar_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  have hce_ok : (ctCisOk cert && ctEqlawsOk cert) = true := by
    cases h : ctCisOk cert && ctEqlawsOk cert <;> simp [h] at hcert ⊢
  rw [hce_ok] at hcert; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  rw [Bool.and_eq_true] at hce_ok
  have h1 := ctSubs_nonneg E cert.subs hs_ok
  have h2 := ctCis_zero E hst_ok cert.cis hce_ok.1
  have h3 := ctEqlaws_zero E cert.eqlaws hce_ok.2
  have h4 := ctTarget_eval E cert.scale cert.target htar_ok
  have htot := PagedLinForm.eval_allZero _ E.val hcert
  rw [PagedLinForm.eval_merge, PagedLinForm.eval_merge, PagedLinForm.eval_merge, h2, h3, h4] at htot
  have hscale_pos : (0 : ℝ) < (cert.scale : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using hsc))
  exact nonneg_of_mul_nonneg_right (by linarith) hscale_pos

def sel4 {Ω α β γ δ : Type*} (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (m : ℕ) (ω : Ω) :
    Option α × Option β × Option γ × Option δ :=
  (if m.testBit 0 then some (a ω) else none, if m.testBit 1 then some (b ω) else none,
   if m.testBit 2 then some (c ω) else none, if m.testBit 3 then some (d ω) else none)

noncomputable def h4 {Ω α β γ δ : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (m : ℕ) : ℝ := H μ (sel4 a b c d m)

def dfz7Step0 : CopyStepSpec := { oldMask := 15, overMask := 6, pairs := [(4, 0), (5, 3)] }
def dfz7Step1 : CopyStepSpec := { oldMask := 63, overMask := 19, pairs := [(6, 2)] }

def dfz7Cert : CopyTowerCert := {
  scale := 2
  steps := [dfz7Step0, dfz7Step1]
  subs := [
    (1, 2, 68, 1), (1, 2, 24, 2), (1, 2, 72, 1), (1, 2, 116, 1),
    (1, 16, 2, 4), (1, 16, 4, 4), (1, 16, 12, 3), (1, 16, 110, 1),
    (1, 32, 22, 2), (1, 32, 70, 1), (1, 32, 84, 1), (1, 32, 30, 8),
    (1, 64, 28, 1), (2, 16, 96, 1), (2, 16, 13, 3), (2, 16, 69, 1),
    (2, 64, 52, 1), (2, 64, 29, 1), (4, 8, 16, 2), (4, 8, 80, 1),
    (4, 16, 11, 2), (4, 32, 64, 1), (4, 64, 17, 2), (4, 64, 11, 1),
    (4, 64, 50, 1), (8, 16, 1, 2), (8, 16, 2, 2), (8, 16, 64, 1),
    (8, 16, 7, 6), (8, 16, 102, 1), (8, 32, 22, 8), (8, 32, 71, 1),
    (8, 32, 87, 3), (8, 64, 1, 1), (8, 64, 2, 1), (8, 64, 23, 2),
    (16, 64, 36, 1), (32, 64, 2, 1), (32, 64, 16, 1), (32, 64, 23, 2)
  ]
  cis := [(0, -12), (1, -4)]
  eqlaws := [
    (0, 16, 1, 3), (0, 48, 9, -1), (0, 18, 3, -6), (0, 20, 5, -7),
    (0, 34, 10, -1), (0, 36, 12, 1), (0, 50, 11, 1), (0, 22, 7, 10),
    (1, 64, 4, 2), (1, 65, 5, -1), (1, 66, 6, -2), (1, 80, 20, -1),
    (1, 81, 21, -2), (1, 83, 23, 4)
  ]
  target := [(1, -3), (2, -4), (3, 5), (4, -3), (5, 6), (6, 7), (7, -8), (9, 2), (10, 2), (11, -2), (12, -2)]
}

lemma dfz7Cert_valid : verifyCopyTower dfz7Cert = true := rfl

def checkRangePow (d base : Nat) (p : Nat → Bool) : Bool :=
  match d with
  | 0 => p base
  | d + 1 => checkRangePow d base p && checkRangePow d (base + 2 ^ d) p

lemma checkRangePow_true (d base : Nat) (p : Nat → Bool)
    (h : checkRangePow d base p = true) : ∀ k, base ≤ k → k < base + 2 ^ d → p k = true := by
  induction d generalizing base with
  | zero =>
    intro k h1 h2
    have hk : k = base := by omega
    subst hk; exact h
  | succ d ih =>
    simp only [checkRangePow, Bool.and_eq_true] at h; intro k h1 h2
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : k < base + 2 ^ d
    · exact ih base h.1 k h1 hlt
    · exact ih (base + 2 ^ d) h.2 k (by omega) (by omega)

def checkMb0 (m1 : Nat) : Bool :=
  match mapBackMask dfz7Step0 m1 with
  | none => true
  | some m2 =>
    !m1.testBit 0 && !m1.testBit 3 && !m1.testBit 6 &&
    (m2.testBit 0 == m1.testBit 4) && (m2.testBit 1 == m1.testBit 1) &&
    (m2.testBit 2 == m1.testBit 2) && (m2.testBit 3 == m1.testBit 5) &&
    !m2.testBit 4 && !m2.testBit 5 && !m2.testBit 6

def checkMb1 (m1 : Nat) : Bool :=
  match mapBackMask dfz7Step1 m1 with
  | none => true
  | some m2 =>
    !m1.testBit 2 && !m1.testBit 3 && !m1.testBit 5 &&
    (m2.testBit 0 == m1.testBit 0) && (m2.testBit 1 == m1.testBit 1) &&
    (m2.testBit 2 == m1.testBit 6) && !m2.testBit 3 &&
    (m2.testBit 4 == m1.testBit 4) && !m2.testBit 5 && !m2.testBit 6

lemma checkMb0_all : checkRangePow 8 0 checkMb0 = true := rfl
lemma checkMb1_all : checkRangePow 8 0 checkMb1 = true := rfl

end CopyTowerSound

end NonShannon

namespace CertChecker

open FinProb NonShannon

inductive NS5Kind
  | M5_abcd
  | M5_acbd
  | C5_abcd
  | C5_acbd
  deriving DecidableEq

def addCmi5 (t : PagedLinForm) (x y w : Nat) (mult : Int) : PagedLinForm :=
  let t := t.add (x ||| w) mult
  let t := t.add (y ||| w) mult
  let t := t.add (x ||| y ||| w) (-mult)
  if w == 0 then t else t.add w (-mult)

lemma eval_addCmi5 {Ω α β γ δ ε : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε)
    (t : PagedLinForm) (x y w : Nat) (mult : Int)
    (hx : x < 32) (hy : y < 32) (hw : w < 32) :
    (addCmi5 t x y w mult).eval (h5 μ a b c d z) =
      t.eval (h5 μ a b c d z) + (mult : ℝ) * cmi5 μ a b c d z x y w := by
  have or32 : ∀ {p q : Nat}, p < 32 → q < 32 → (p ||| q) < 32 := fun hp hq =>
    Nat.or_lt_two_pow (n := 5) hp hq
  have hxw : (x ||| w) < 32 := or32 hx hw
  have hyw : (y ||| w) < 32 := or32 hy hw
  have hxyw : (x ||| y ||| w) < 32 := or32 (or32 hx hy) hw
  unfold addCmi5 cmi5
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte, h5_zero]
    rw [PagedLinForm.eval_add _ _ _ _ hxyw, PagedLinForm.eval_add _ _ _ _ hyw,
      PagedLinForm.eval_add _ _ _ _ hxw]
    push_cast; ring
  · have hcond : (w == 0) = false := by simp [hw0]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [PagedLinForm.eval_add _ _ _ _ hw, PagedLinForm.eval_add _ _ _ _ hxyw,
      PagedLinForm.eval_add _ _ _ _ hyw, PagedLinForm.eval_add _ _ _ _ hxw]
    push_cast; ring

def addIng5 (t : PagedLinForm) (sw : Bool) (mult : Int) : PagedLinForm :=
  if !sw then
    addCmi5 (addCmi5 (addCmi5 (addCmi5 t 1 2 0 (-mult)) 1 2 4 mult) 1 2 8 mult) 4 8 0 mult
  else
    addCmi5 (addCmi5 (addCmi5 (addCmi5 t 1 4 0 (-mult)) 1 4 2 mult) 1 4 8 mult) 2 8 0 mult

private lemma eval_addIng5_false {Ω α β γ δ ε : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε)
    (t : PagedLinForm) (m : Int) :
    (addIng5 t false m).eval (h5 μ a b c d z) =
      t.eval (h5 μ a b c d z) + (m : ℝ) * ing5 μ a b c d z := by
  unfold addIng5 ing5
  simp only [Bool.not_false, ↓reduceIte]
  rw [eval_addCmi5 μ a b c d z _ 4 8 0 m (by omega) (by omega) (by omega),
      eval_addCmi5 μ a b c d z _ 1 2 8 m (by omega) (by omega) (by omega),
      eval_addCmi5 μ a b c d z _ 1 2 4 m (by omega) (by omega) (by omega),
      eval_addCmi5 μ a b c d z _ 1 2 0 (-m) (by omega) (by omega) (by omega)]
  push_cast; ring

private lemma eval_addIng5_true {Ω α β γ δ ε : Type*} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε)
    (t : PagedLinForm) (m : Int) :
    (addIng5 t true m).eval (h5 μ a b c d z) =
      t.eval (h5 μ a b c d z) + (m : ℝ) * ing5Sw μ a b c d z := by
  unfold addIng5 ing5Sw
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [eval_addCmi5 μ a b c d z _ 2 8 0 m (by omega) (by omega) (by omega),
      eval_addCmi5 μ a b c d z _ 1 4 8 m (by omega) (by omega) (by omega),
      eval_addCmi5 μ a b c d z _ 1 4 2 m (by omega) (by omega) (by omega),
      eval_addCmi5 μ a b c d z _ 1 4 0 (-m) (by omega) (by omega) (by omega)]
  push_cast; ring

def ns5Tree (fam : NS5Kind) (k : Nat) : PagedLinForm :=
  let ki : Int := Int.ofNat k
  let c2 : Int := Int.ofNat (k * (k - 1) / 2)
  match fam with
  | .M5_abcd =>
    addCmi5 (addCmi5 (addCmi5 (addCmi5 (addIng5
      (addCmi5 PagedLinForm.zero 2 16 1 1) false ki) 1 16 2 ki) 1 2 16 ki) 1 4 2 c2) 1 2 4 c2
  | .M5_acbd =>
    addCmi5 (addCmi5 (addCmi5 (addCmi5 (addIng5
      (addCmi5 PagedLinForm.zero 2 16 1 1) true ki) 1 16 2 ki) 1 2 16 ki) 1 4 2 c2) 1 2 4 c2
  | .C5_abcd =>
    addCmi5 (addCmi5 (addCmi5 (addCmi5 (addIng5
      (addCmi5 PagedLinForm.zero 1 2 16 1) false ki) 1 16 2 ki) 2 16 1 ki) 1 4 2 c2) 2 4 1 c2
  | .C5_acbd =>
    addCmi5 (addCmi5 (addCmi5 (addCmi5 (addIng5
      (addCmi5 PagedLinForm.zero 1 2 16 1) true ki) 1 16 2 ki) 2 16 1 ki) 1 4 2 c2) 2 4 1 c2

theorem eval_ns5Tree_nonneg {Ω : Type*} {α β γ δ ε : Type v} [Fintype Ω] (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε)
    (fam : NS5Kind) (k : Nat) :
    0 ≤ (ns5Tree fam k).eval (h5 μ a b c d z) := by
  cases fam with
  | M5_abcd =>
    have hM := (matus5_ineq k μ a b c d z).1
    unfold ns5Tree
    rw [eval_addCmi5 μ a b c d z _ 1 2 4 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 4 2 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 2 16 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 16 2 _ (by omega) (by omega) (by omega),
        eval_addIng5_false,
        eval_addCmi5 μ a b c d z _ 2 16 1 1 (by omega) (by omega) (by omega),
        PagedLinForm.eval_zero]
    unfold M5 at hM; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_one]; linarith
  | M5_acbd =>
    have hM := (matus5_ineq k μ a b c d z).2
    unfold ns5Tree
    rw [eval_addCmi5 μ a b c d z _ 1 2 4 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 4 2 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 2 16 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 16 2 _ (by omega) (by omega) (by omega),
        eval_addIng5_true,
        eval_addCmi5 μ a b c d z _ 2 16 1 1 (by omega) (by omega) (by omega),
        PagedLinForm.eval_zero]
    unfold M5Sw at hM; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_one]; linarith
  | C5_abcd =>
    have hC := (csirmaz5_ineq k μ a b c d z).1
    unfold ns5Tree
    rw [eval_addCmi5 μ a b c d z _ 2 4 1 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 4 2 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 2 16 1 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 16 2 _ (by omega) (by omega) (by omega),
        eval_addIng5_false,
        eval_addCmi5 μ a b c d z _ 1 2 16 1 (by omega) (by omega) (by omega),
        PagedLinForm.eval_zero]
    unfold C5 at hC; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_one]; linarith
  | C5_acbd =>
    have hC := (csirmaz5_ineq k μ a b c d z).2
    unfold ns5Tree
    rw [eval_addCmi5 μ a b c d z _ 2 4 1 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 4 2 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 2 16 1 _ (by omega) (by omega) (by omega),
        eval_addCmi5 μ a b c d z _ 1 16 2 _ (by omega) (by omega) (by omega),
        eval_addIng5_true,
        eval_addCmi5 μ a b c d z _ 1 2 16 1 (by omega) (by omega) (by omega),
        PagedLinForm.eval_zero]
    unfold C5Sw at hC; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_one]; linarith

end CertChecker

end C3aGHR
