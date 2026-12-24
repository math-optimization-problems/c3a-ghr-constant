module

public import C3eDual.PoincareTail
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

namespace C3eDual

open scoped Pointwise BigOperators


noncomputable def pairMinSum (βD : ℝ) {m : ℕ} (s : Fin m → ℤ) : ℝ :=
  ∑ z ∈ Fintype.piFinset (fun j : Fin m => (M1 - M1).filter (fun d => d + s j ∈ M1 - M1)),
    min (∏ j : Fin m, Real.exp (-βD * (cD1Nat (z j) : ℝ)))
        (∏ j : Fin m, Real.exp (-βD * (cD1Nat (z j + s j) : ℝ)))

theorem pairMinSum_def (βD : ℝ) {m : ℕ} (s : Fin m → ℤ) :
    pairMinSum βD s =
      ∑ z ∈ Fintype.piFinset (fun j : Fin m => (M1 - M1).filter (fun d => d + s j ∈ M1 - M1)),
        min (∏ j : Fin m, Real.exp (-βD * (cD1Nat (z j) : ℝ)))
            (∏ j : Fin m, Real.exp (-βD * (cD1Nat (z j + s j) : ℝ))) := by rfl

def shiftV2 (m : ℕ) : Fin m → ℤ := fun j =>
  if j.val = 0 then (paramB : ℤ)
  else if j.val + 1 = m then -(paramA : ℤ)
  else 35

theorem shiftV2_def (m : ℕ) (j : Fin m) :
    shiftV2 m j = (if j.val = 0 then (paramB : ℤ) else if j.val + 1 = m then -(paramA : ℤ) else 35) := by rfl

def kOfStep (d : Fin paramL → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => i.val < j), d i

def uOfStep (d : Fin paramL → ℤ) (i : Fin paramL) : ℤ :=
  kOfStep d i.val * (paramA : ℤ) - kOfStep d (i.val + 1) * (paramB : ℤ)

theorem kOfStep_zero (d : Fin paramL → ℤ) : kOfStep d 0 = 0 := by
  simp [kOfStep]

theorem kOfStep_step (d : Fin paramL → ℤ) (i : Fin paramL) :
    kOfStep d (i.val + 1) - kOfStep d i.val = d i := by
  have hsplit : (Finset.univ.filter fun j : Fin paramL => j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin paramL => j.val < i.val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin paramL => j.val < i.val) := by simp
  dsimp only [kOfStep]
  rw [hsplit, Finset.sum_insert hnot]; ring

theorem kOfStep_L (d : Fin paramL → ℤ) : kOfStep d paramL = ∑ i : Fin paramL, d i := by
  dsimp only [kOfStep]
  congr 1; ext i; simp

theorem kOfStep_TV (d : Fin paramL → ℤ) : kernelTV (kOfStep d) = ∑ i : Fin paramL, (d i).natAbs := by
  rw [kernelTV_def]; simp_rw [kernelStep_def, kOfStep_step]

noncomputable def fibMinW (βD : ℝ) (u : Fin paramL → ℤ) : ℝ :=
  let Dall := Fintype.piFinset fun _ : Fin paramL => M1 - M1
  let wD : (Fin paramL → ℤ) → ℝ := fun z => ∏ i : Fin paramL, Real.exp (-βD * (cD1Nat (z i) : ℝ))
  ∑ p ∈ (Dall ×ˢ Dall).filter (fun p => ∀ i, p.1 i - p.2 i = u i), min (wD p.1) (wD p.2)

theorem fibMinW_nonneg (βD : ℝ) (u : Fin paramL → ℤ) : 0 ≤ fibMinW βD u :=
  Finset.sum_nonneg fun _ _ => le_min
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem fibMinW_le_prod_F1 (βD : ℝ) (u : Fin paramL → ℤ) :
    fibMinW βD u ≤ ∏ i : Fin paramL, F1 βD (u i) := by
  dsimp only [fibMinW]
  let Dall := Fintype.piFinset fun _ : Fin paramL => M1 - M1
  let wD : (Fin paramL → ℤ) → ℝ := fun z => ∏ i : Fin paramL, Real.exp (-βD * (cD1Nat (z i) : ℝ))
  let Zvalid := Fintype.piFinset fun i : Fin paramL => (M1 - M1).filter fun d => d + u i ∈ M1 - M1
  have hbij : ∑ p ∈ (Dall ×ˢ Dall).filter (fun p => ∀ i, p.1 i - p.2 i = u i), min (wD p.1) (wD p.2) =
      ∑ y ∈ Zvalid, min (wD (fun i => y i + u i)) (wD y) := by
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hu⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp h2 i, ?_⟩
      have hi : p.2 i + u i = p.1 i := by linarith only [hu i]
      rw [hi]; exact Fintype.mem_piFinset.mp h1 i
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      refine Prod.ext (funext fun i => ?_) heq
      have hy : p1.2 i = p2.2 i := congrFun heq i
      linarith only [h1 i, h2 i, hy]
    · intro y hy
      refine ⟨(fun i => y i + u i, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, fun i => by ring⟩, rfl⟩
      · exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
      · exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1
    · intro p hp
      have hu := (Finset.mem_filter.mp hp).2
      have h1 : (fun i => p.2 i + u i) = p.1 := funext fun i => by linarith only [hu i]
      rw [h1]
  rw [hbij]
  have hpt : ∀ y ∈ Zvalid,
      min (wD (fun i => y i + u i)) (wD y) ≤
        ∏ i : Fin paramL, Real.exp (-(βD / 2) * ((cD1Nat (y i) : ℝ) + (cD1Nat (y i + u i) : ℝ))) := by
    intro y _
    have hprod_eq : ∀ f : Fin paramL → ℕ,
        ∏ i : Fin paramL, Real.exp (-βD * (f i : ℝ)) = Real.exp (∑ i : Fin paramL, -βD * (f i : ℝ)) :=
      fun f => (Real.exp_sum Finset.univ (fun i => -βD * (f i : ℝ))).symm
    have hprod_half : ∏ i : Fin paramL, Real.exp (-(βD / 2) * ((cD1Nat (y i) : ℝ) + (cD1Nat (y i + u i) : ℝ))) =
        Real.exp ((∑ i : Fin paramL, -βD * (cD1Nat (y i + u i) : ℝ) +
                   ∑ i : Fin paramL, -βD * (cD1Nat (y i) : ℝ)) / 2) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_add_distrib]
      symm; rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [wD]
    rw [hprod_eq (fun i => cD1Nat (y i + u i)), hprod_eq (fun i => cD1Nat (y i)), hprod_half]
    set A := ∑ i : Fin paramL, -βD * (cD1Nat (y i + u i) : ℝ)
    set B := ∑ i : Fin paramL, -βD * (cD1Nat (y i) : ℝ)
    by_cases hAB : A ≤ B
    · exact (min_le_left _ _).trans (Real.exp_le_exp.mpr (by linarith only [hAB]))
    · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by linarith only [hAB]))
  calc ∑ y ∈ Zvalid, min (wD (fun i => y i + u i)) (wD y)
      ≤ ∑ y ∈ Zvalid, ∏ i : Fin paramL, Real.exp (-(βD / 2) * ((cD1Nat (y i) : ℝ) + (cD1Nat (y i + u i) : ℝ))) :=
          Finset.sum_le_sum hpt
    _ = ∏ i : Fin paramL, F1 βD (u i) := by
          simp_rw [F1_def]
          exact (Finset.prod_univ_sum (fun i : Fin paramL => (M1 - M1).filter fun d => d + u i ∈ M1 - M1)
            (fun _ d => Real.exp (-(βD / 2) * ((cD1Nat d : ℝ) + (cD1Nat (d + _) : ℝ))))).symm

theorem fibMinW_le_ratio_prod (βD : ℝ) (u : Fin paramL → ℤ) (g : Fin paramL → ℝ)
    (hg : ∀ i, F1 βD (u i) ≤ g i * ZD1 βD) :
    fibMinW βD u ≤ (ZD1 βD) ^ paramL * ∏ i : Fin paramL, g i := by
  have h1 := fibMinW_le_prod_F1 βD u
  have h2 : ∏ i : Fin paramL, F1 βD (u i) ≤ ∏ i : Fin paramL, (g i * ZD1 βD) :=
    Finset.prod_le_prod₀ (fun i _ => F1_nonneg βD _) (fun i _ => hg i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  linarith only [h1, h2]

private theorem card_filter_add_not_local {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  conv_rhs => rw [← hu]
  exact (Finset.card_union_of_disjoint hd).symm

theorem fibMinW_block_eq (βD : ℝ) {m : ℕ} (a : ℕ) (ham : a + m ≤ paramL)
    (s : Fin m → ℤ) (u : Fin paramL → ℤ) (negSign : Bool)
    (hsupp : ∀ i : Fin paramL,
      if h : a ≤ i.val ∧ i.val < a + m then
        u i = if negSign then -s ⟨i.val - a, by omega⟩ else s ⟨i.val - a, by omega⟩
      else u i = 0) :
    fibMinW βD u = (ZD1 βD) ^ (paramL - m) * pairMinSum βD s := by
  dsimp only [fibMinW]
  let Dall := Fintype.piFinset fun _ : Fin paramL => M1 - M1
  let wD : (Fin paramL → ℤ) → ℝ := fun z => ∏ i : Fin paramL, Real.exp (-βD * (cD1Nat (z i) : ℝ))
  let baseOf : (Fin paramL → ℤ) × (Fin paramL → ℤ) → (Fin paramL → ℤ) :=
    fun p => if negSign then p.1 else p.2
  let sFull : Fin paramL → ℤ := fun i =>
    if h : a ≤ i.val ∧ i.val < a + m then s ⟨i.val - a, by omega⟩ else 0
  let Zfull := Fintype.piFinset fun i : Fin paramL => (M1 - M1).filter fun d => d + sFull i ∈ M1 - M1
  have hbij1 : ∑ p ∈ (Dall ×ˢ Dall).filter (fun p => ∀ i, p.1 i - p.2 i = u i), min (wD p.1) (wD p.2) =
      ∑ y ∈ Zfull, min (wD y) (wD (fun i => y i + sFull i)) := by
    refine Finset.sum_bij (fun p _ => baseOf p) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hu⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hsi := hsupp i
      dsimp only [baseOf, sFull]
      cases negSign <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsi ⊢
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp h2 i, ?_⟩
        split_ifs at hsi ⊢ with h
        · have : p.2 i + s ⟨i.val - a, by omega⟩ = p.1 i := by linarith only [hu i, hsi]
          rw [this]; exact Fintype.mem_piFinset.mp h1 i
        · simp only [add_zero]; exact Fintype.mem_piFinset.mp h2 i
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp h1 i, ?_⟩
        split_ifs at hsi ⊢ with h
        · have : p.1 i + s ⟨i.val - a, by omega⟩ = p.2 i := by linarith only [hu i, hsi]
          rw [this]; exact Fintype.mem_piFinset.mp h2 i
        · simp only [add_zero]; exact Fintype.mem_piFinset.mp h1 i
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      dsimp only [baseOf] at heq
      cases negSign <;> simp only [Bool.false_eq_true, ite_false, ite_true] at heq
      · refine Prod.ext (funext fun i => ?_) heq
        have := congrFun heq i; linarith only [h1 i, h2 i, this]
      · refine Prod.ext heq (funext fun i => ?_)
        have := congrFun heq i; linarith only [h1 i, h2 i, this]
    · intro y hy
      cases hns : negSign
      · refine ⟨(fun i => y i + sFull i, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, fun i => ?_⟩, by simp [baseOf, hns]⟩
        · exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
        · exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1
        · have hsi := hsupp i; simp only [hns, Bool.false_eq_true, ite_false] at hsi
          dsimp only [sFull]; split_ifs at hsi ⊢ <;> linarith only [hsi]
      · refine ⟨(y, fun i => y i + sFull i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, fun i => ?_⟩, by simp [baseOf, hns]⟩
        · exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1
        · exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
        · have hsi := hsupp i; simp only [hns, ite_true] at hsi
          dsimp only [sFull]; split_ifs at hsi ⊢ <;> linarith only [hsi]
    · intro p hp
      have hu := (Finset.mem_filter.mp hp).2
      cases hns : negSign <;> simp only [baseOf, hns, Bool.false_eq_true, ite_false, ite_true]
      · have heq1 : (fun i => p.2 i + sFull i) = p.1 := funext fun i => by
          have hsi := hsupp i; simp only [hns, Bool.false_eq_true, ite_false] at hsi
          dsimp only [sFull]; split_ifs at hsi ⊢ <;> linarith only [hu i, hsi]
        rw [heq1, min_comm]
      · have heq2 : (fun i => p.1 i + sFull i) = p.2 := funext fun i => by
          have hsi := hsupp i; simp only [hns, ite_true] at hsi
          dsimp only [sFull]; split_ifs at hsi ⊢ <;> linarith only [hu i, hsi]
        rw [heq2]
  rw [hbij1]
  let Iin : Finset (Fin paramL) := Finset.univ.filter fun i => a ≤ i.val ∧ i.val < a + m
  let Iout : Finset (Fin paramL) := Finset.univ.filter fun i => ¬ (a ≤ i.val ∧ i.val < a + m)
  let Zout := Fintype.piFinset fun _ : {i : Fin paramL // i ∈ Iout} => M1 - M1
  let Zin := Fintype.piFinset fun j : Fin m => (M1 - M1).filter fun d => d + s j ∈ M1 - M1
  let glue : (({i : Fin paramL // i ∈ Iout} → ℤ) × (Fin m → ℤ)) → (Fin paramL → ℤ) := fun p i =>
    if h : a ≤ i.val ∧ i.val < a + m then p.2 ⟨i.val - a, by omega⟩
    else p.1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hbij2 : ∑ y ∈ Zfull, min (wD y) (wD (fun i => y i + sFull i)) =
      ∑ p ∈ Zout ×ˢ Zin,
        (∏ i : {i : Fin paramL // i ∈ Iout}, Real.exp (-βD * (cD1Nat (p.1 i) : ℝ))) *
        min (∏ j : Fin m, Real.exp (-βD * (cD1Nat (p.2 j) : ℝ)))
            (∏ j : Fin m, Real.exp (-βD * (cD1Nat (p.2 j + s j) : ℝ))) := by
    refine (Finset.sum_bij (fun p _ => glue p) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hpo, hpi⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      dsimp only [glue, sFull]
      split_ifs with h
      · exact Fintype.mem_piFinset.mp hpi ⟨i.val - a, by omega⟩
      · have hm := Fintype.mem_piFinset.mp hpo ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        exact Finset.mem_filter.mpr ⟨hm, by simpa using hm⟩
    · intro p1 _ p2 _ heq
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · have hi := congrFun heq i.val
        have hnot : ¬ (a ≤ i.val.val ∧ i.val.val < a + m) := (Finset.mem_filter.mp i.property).2
        simp only [glue, hnot, dite_false] at hi; exact hi
      · have hjlt : a + j.val < paramL := by have := j.isLt; omega
        have hj := congrFun heq ⟨a + j.val, hjlt⟩
        have hin : a ≤ a + j.val ∧ a + j.val < a + m := by have := j.isLt; omega
        dsimp only [glue] at hj
        rw [dite_eq_left_of_eq_true (eq_true hin), dite_eq_left_of_eq_true (eq_true hin)] at hj
        have hfin : (⟨a + j.val - a, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by show a + j.val - a = j.val; omega)
        rwa [hfin] at hj
    · intro y hy
      refine ⟨(fun i => y i.val, fun j => y ⟨a + j.val, by have := j.isLt; omega⟩),
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i.val)).1,
          Fintype.mem_piFinset.mpr fun j => ?_⟩, ?_⟩
      · have hjlt : a + j.val < paramL := by have := j.isLt; omega
        have hj := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy ⟨a + j.val, hjlt⟩)
        have hin : a ≤ a + j.val ∧ a + j.val < a + m := by have := j.isLt; omega
        have hsj : sFull ⟨a + j.val, hjlt⟩ = s j := by
          dsimp only [sFull]; rw [dite_eq_left_of_eq_true (eq_true hin)]
          exact congrArg s (Fin.ext (by show a + j.val - a = j.val; omega))
        rw [hsj] at hj; exact Finset.mem_filter.mpr hj
      · funext i; dsimp only [glue]; split_ifs with h
        · exact congrArg y (Fin.ext (by show a + (i.val - a) = i.val; omega))
        · rfl
    · intro p _
      have hsplit_prod : ∀ f : Fin paramL → ℝ,
          ∏ i : Fin paramL, f i =
            (∏ i : {i : Fin paramL // i ∈ Iout}, f i.val) *
            (∏ j : Fin m, f ⟨a + j.val, by have := j.isLt; omega⟩) := by
        intro f
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin paramL => ¬ (a ≤ i.val ∧ i.val < a + m))]
        congr 1
        · exact (Finset.prod_coe_sort Iout f).symm
        · refine Finset.prod_bij (fun i hi => ⟨i.val - a, by have h := (Finset.mem_filter.mp hi).2; push Not at h; omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro i1 hi1 i2 hi2 heq
            have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
            push Not at h1 h2
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
          · intro j _
            have hjlt : a + j.val < paramL := by have := j.isLt; omega
            have hin : a ≤ a + j.val ∧ a + j.val < a + m := by have := j.isLt; omega
            refine ⟨⟨a + j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr hin⟩,
              Fin.ext (by show a + j.val - a = j.val; omega)⟩
          · intro i hi
            have h1 := (Finset.mem_filter.mp hi).2; push Not at h1
            exact congrArg f (Fin.ext (by show i.val = a + (i.val - a); omega))
      have hout_eq0 : ∀ i : {i : Fin paramL // i ∈ Iout}, glue p i.val = p.1 i := fun i => by
        have hnot : ¬ (a ≤ i.val.val ∧ i.val.val < a + m) := (Finset.mem_filter.mp i.property).2
        dsimp only [glue]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
      have hout_eq : ∀ i : {i : Fin paramL // i ∈ Iout}, glue p i.val + sFull i.val = p.1 i := fun i => by
        have hnot : ¬ (a ≤ i.val.val ∧ i.val.val < a + m) := (Finset.mem_filter.mp i.property).2
        dsimp only [glue, sFull]
        rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hnot), add_zero]
      have hin_eq0 : ∀ j : Fin m, glue p ⟨a + j.val, by have := j.isLt; omega⟩ = p.2 j := fun j => by
        have hin : a ≤ a + j.val ∧ a + j.val < a + m := by have := j.isLt; omega
        dsimp only [glue]; rw [dite_eq_left_of_eq_true (eq_true hin)]
        exact congrArg p.2 (Fin.ext (by show a + j.val - a = j.val; omega))
      have hin_eq : ∀ j : Fin m,
          glue p ⟨a + j.val, by have := j.isLt; omega⟩ + sFull ⟨a + j.val, by have := j.isLt; omega⟩ = p.2 j + s j := fun j => by
        have hin : a ≤ a + j.val ∧ a + j.val < a + m := by have := j.isLt; omega
        dsimp only [glue, sFull]
        rw [dite_eq_left_of_eq_true (eq_true hin), dite_eq_left_of_eq_true (eq_true hin)]
        have hfin : (⟨a + j.val - a, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by show a + j.val - a = j.val; omega)
        rw [hfin]
      dsimp only [wD]
      rw [hsplit_prod (fun i => Real.exp (-βD * (cD1Nat (glue p i) : ℝ))),
          hsplit_prod (fun i => Real.exp (-βD * (cD1Nat (glue p i + sFull i) : ℝ)))]
      have hA : ∏ i : {i : Fin paramL // i ∈ Iout}, Real.exp (-βD * (cD1Nat (glue p i.val) : ℝ)) =
          ∏ i : {i : Fin paramL // i ∈ Iout}, Real.exp (-βD * (cD1Nat (p.1 i) : ℝ)) :=
        Finset.prod_congr rfl fun i _ => by rw [hout_eq0 i]
      have hB : ∏ i : {i : Fin paramL // i ∈ Iout}, Real.exp (-βD * (cD1Nat (glue p i.val + sFull i.val) : ℝ)) =
          ∏ i : {i : Fin paramL // i ∈ Iout}, Real.exp (-βD * (cD1Nat (p.1 i) : ℝ)) :=
        Finset.prod_congr rfl fun i _ => by rw [hout_eq i]
      have hC : ∏ j : Fin m, Real.exp (-βD * (cD1Nat (glue p ⟨a + j.val, by have := j.isLt; omega⟩) : ℝ)) =
          ∏ j : Fin m, Real.exp (-βD * (cD1Nat (p.2 j) : ℝ)) :=
        Finset.prod_congr rfl fun j _ => by rw [hin_eq0 j]
      have hD : ∏ j : Fin m, Real.exp (-βD * (cD1Nat (glue p ⟨a + j.val, by have := j.isLt; omega⟩ + sFull ⟨a + j.val, by have := j.isLt; omega⟩) : ℝ)) =
          ∏ j : Fin m, Real.exp (-βD * (cD1Nat (p.2 j + s j) : ℝ)) :=
        Finset.prod_congr rfl fun j _ => by rw [hin_eq j]
      rw [hA, hB, hC, hD]
      rw [mul_min_of_nonneg _ _ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  rw [hbij2, Finset.sum_product]
  have hfact : ∑ x ∈ Zout, ∑ y ∈ Zin,
      (∏ i : {i : Fin paramL // i ∈ Iout}, Real.exp (-βD * (cD1Nat (x i) : ℝ))) *
      min (∏ j : Fin m, Real.exp (-βD * (cD1Nat (y j) : ℝ)))
          (∏ j : Fin m, Real.exp (-βD * (cD1Nat (y j + s j) : ℝ))) =
      (∑ x ∈ Zout, ∏ i : {i : Fin paramL // i ∈ Iout}, Real.exp (-βD * (cD1Nat (x i) : ℝ))) *
      pairMinSum βD s := by
    rw [Finset.sum_mul, pairMinSum_def]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hfact]
  congr 1
  rw [(Finset.prod_univ_sum (fun _ : {i : Fin paramL // i ∈ Iout} => M1 - M1)
        (fun _ d => Real.exp (-βD * (cD1Nat d : ℝ)))).symm,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, ZD1_def]
  congr 1
  have hcard_in : Iin.card = m := by
    refine (Finset.card_bij (fun i hi => (⟨i.val - a, by have h := (Finset.mem_filter.mp hi).2; omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · intro i1 hi1 i2 hi2 heq
      have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    · intro j _
      have hjlt : a + j.val < paramL := by have := j.isLt; omega
      exact ⟨⟨a + j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show a ≤ a + j.val ∧ a + j.val < a + m; have := j.isLt; omega⟩,
        Fin.ext (by show a + j.val - a = j.val; omega)⟩
  have htot := card_filter_add_not_local (Finset.univ : Finset (Fin paramL))
    (fun i : Fin paramL => a ≤ i.val ∧ i.val < a + m)
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  change Iin.card + Iout.card = paramL at htot
  omega


def Kbox : Finset (Fin paramL → ℤ) :=
  Fintype.piFinset fun _ : Fin paramL => Finset.Icc (-324 : ℤ) 324

def Ksteps : Finset (Fin paramL → ℤ) :=
  Kbox.filter fun d =>
    (∑ i : Fin paramL, d i = 0) ∧ (∀ j ≤ paramL, |kOfStep d j| ≤ 162) ∧
    2 ≤ ∑ i : Fin paramL, (d i).natAbs ∧ 2 ∣ ∑ i : Fin paramL, (d i).natAbs

private theorem regV2_bound {βD fD2 fD3 fD4 fD5 fB fA f35 : ℝ}
    (hfD2 : pairMinSum βD (shiftV2 2) ≤ fD2 * (ZD1 βD) ^ 2)
    (hfD3 : pairMinSum βD (shiftV2 3) ≤ fD3 * (ZD1 βD) ^ 3)
    (hfD4 : pairMinSum βD (shiftV2 4) ≤ fD4 * (ZD1 βD) ^ 4)
    (hfD5 : pairMinSum βD (shiftV2 5) ≤ fD5 * (ZD1 βD) ^ 5)
    (hfB : F1 βD (paramB : ℤ) ≤ fB * ZD1 βD)
    (hfA : F1 βD (paramA : ℤ) ≤ fA * ZD1 βD)
    (hf35 : F1 βD 35 ≤ f35 * ZD1 βD) (hf35_lt1 : f35 < 1) :
    (1 / 2 : ℝ) * ∑ d ∈ Ksteps.filter (fun d => ∑ i : Fin paramL, (d i).natAbs = 2), fibMinW βD (uOfStep d) ≤
      (ZD1 βD) ^ paramL * (63 * fD2 + 62 * fD3 + 61 * fD4 + 60 * fD5 + 59 * (fB * fA * f35 ^ 4 / (1 - f35))) := by
  have hZD_pos : 0 < ZD1 βD := ZD1_pos βD
  have hfB_nn : 0 ≤ fB := by have := F1_nonneg βD (paramB : ℤ); nlinarith only [hfB, this, hZD_pos]
  have hfA_nn : 0 ≤ fA := by have := F1_nonneg βD (paramA : ℤ); nlinarith only [hfA, this, hZD_pos]
  have hf35_nn : 0 ≤ f35 := by have := F1_nonneg βD 35; nlinarith only [hf35, this, hZD_pos]
  let KV2 := Ksteps.filter fun d => ∑ i : Fin paramL, (d i).natAbs = 2
  let Pairs := (Finset.univ : Finset (Fin paramL × Fin paramL)).filter fun p => p.1 < p.2
  let makeD : (Fin paramL × Fin paramL) × Bool → (Fin paramL → ℤ) := fun t i =>
    let e : ℤ := if t.2 then 1 else -1
    if i = t.1.1 then e else if i = t.1.2 then -e else 0
  have hV2_sub : KV2 ⊆ (Pairs ×ˢ (Finset.univ : Finset Bool)).image makeD := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdK, htv2⟩
    rcases (Finset.mem_filter.mp hdK).2 with ⟨hsum0, _, _, _⟩
    have hexPos : ∃ i1 : Fin paramL, 0 < d i1 := by
      by_contra hall; push Not at hall
      have hzero : ∀ i : Fin paramL, d i = 0 := fun i => by
        by_contra hne
        have hlt : d i < 0 := lt_of_le_of_ne (hall i) hne
        have hsum_lt : ∑ j : Fin paramL, d j < 0 :=
          calc ∑ j : Fin paramL, d j = d i + ∑ j ∈ Finset.univ.erase i, d j := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
            _ < 0 + 0 := add_lt_add_of_lt_of_le hlt (Finset.sum_nonpos fun j _ => hall j)
            _ = 0 := zero_add 0
        linarith only [hsum0, hsum_lt]
      have : ∑ i : Fin paramL, (d i).natAbs = 0 := Finset.sum_eq_zero fun i _ => by rw [hzero i]; rfl
      omega
    have hexNeg : ∃ i2 : Fin paramL, d i2 < 0 := by
      by_contra hall; push Not at hall
      have hzero : ∀ i : Fin paramL, d i = 0 := fun i => by
        by_contra hne
        have hgt : 0 < d i := lt_of_le_of_ne (hall i) (Ne.symm hne)
        have hsum_gt : 0 < ∑ j : Fin paramL, d j :=
          calc 0 = 0 + 0 := (zero_add 0).symm
            _ < d i + ∑ j ∈ Finset.univ.erase i, d j := add_lt_add_of_lt_of_le hgt (Finset.sum_nonneg fun j _ => hall j)
            _ = ∑ j : Fin paramL, d j := Finset.add_sum_erase _ _ (Finset.mem_univ i)
        linarith only [hsum0, hsum_gt]
      have : ∑ i : Fin paramL, (d i).natAbs = 0 := Finset.sum_eq_zero fun i _ => by rw [hzero i]; rfl
      omega
    rcases hexPos with ⟨i1, hi1⟩; rcases hexNeg with ⟨i2, hi2⟩
    have hne12 : i1 ≠ i2 := fun h => by subst h; omega
    have hpair_sum : (d i1).natAbs + (d i2).natAbs +
        ∑ i ∈ (Finset.univ.erase i1).erase i2, (d i).natAbs = 2 := by
      rw [← htv2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i2⟩)]
      ring
    have hd1 : d i1 = 1 := by omega
    have hd2 : d i2 = -1 := by omega
    have hrest0 : ∀ i : Fin paramL, i ≠ i1 → i ≠ i2 → d i = 0 := fun i h1 h2 => by
      have h0 : ∑ j ∈ (Finset.univ.erase i1).erase i2, (d j).natAbs = 0 := by omega
      have hi_mem : i ∈ (Finset.univ.erase i1).erase i2 :=
        Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩⟩
      have := Finset.sum_eq_zero_iff.mp h0 i hi_mem; omega
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · refine Finset.mem_image.mpr ⟨((i1, i2), true), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_univ _⟩, funext fun i => ?_⟩
      dsimp only [makeD]
      by_cases h1 : i = i1
      · subst h1; simp [hd1]
      · by_cases h2 : i = i2
        · subst h2; simp [hne12.symm, hd2]
        · simp [h1, h2, hrest0 i h1 h2]
    · refine Finset.mem_image.mpr ⟨((i2, i1), false), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.mem_univ _⟩, funext fun i => ?_⟩
      dsimp only [makeD]
      by_cases h1 : i = i2
      · subst h1; simp [hd2]
      · by_cases h2 : i = i1
        · subst h2; simp [hne12, hd1]
        · simp [h1, h2, hrest0 i h2 h1]
  have hmakeD_inj : Set.InjOn makeD ((Pairs ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _) := by
    intro t1 ht1 t2 ht2 heq
    have h1lt := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht1)).1).2
    have h2lt := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht2)).1).2
    have hne1 : t1.1.1 ≠ t1.1.2 := ne_of_lt h1lt
    have eval1 := congrFun heq t1.1.1
    have eval2 := congrFun heq t1.1.2
    dsimp only [makeD] at eval1 eval2
    simp only [ite_true, hne1.symm, ite_false] at eval1 eval2
    have h1in : t1.1.1 = t2.1.1 ∨ t1.1.1 = t2.1.2 := by
      by_contra h; push Not at h; simp only [h.1, h.2, ite_false] at eval1
      cases h1b : t1.2 <;> simp [h1b] at eval1
    have h2in : t1.1.2 = t2.1.1 ∨ t1.1.2 = t2.1.2 := by
      by_contra h; push Not at h; simp only [h.1, h.2, ite_false] at eval2
      cases h1b : t1.2 <;> simp [h1b] at eval2
    have hp_eq : t1.1 = t2.1 := by
      rcases h1in with ha | ha <;> rcases h2in with hb | hb
      · exfalso; exact hne1 (ha.trans hb.symm)
      · exact Prod.ext ha hb
      · exfalso; rw [ha, hb] at h1lt; exact lt_asymm h1lt h2lt
      · exfalso; exact hne1 (ha.trans hb.symm)
    have hb_eq : t1.2 = t2.2 := by
      have hfst : t1.1.1 = t2.1.1 := congrArg Prod.fst hp_eq
      simp only [hfst, ite_true] at eval1
      cases h1b : t1.2 <;> cases h2b : t2.2 <;> simp [h1b, h2b] at eval1 ⊢
    exact Prod.ext hp_eq hb_eq
  have hu_V2 : ∀ (p : Fin paramL × Fin paramL) (hplt : p.1 < p.2) (sgn : Bool) (i : Fin paramL),
      let r := p.2.val - p.1.val + 1
      if h : p.1.val ≤ i.val ∧ i.val < p.1.val + r then
        uOfStep (makeD (p, sgn)) i =
          if sgn then -shiftV2 r ⟨i.val - p.1.val, by omega⟩
          else shiftV2 r ⟨i.val - p.1.val, by omega⟩
      else uOfStep (makeD (p, sgn)) i = 0 := by
    intro p hplt sgn i r
    have hk_val : ∀ j ≤ paramL, kOfStep (makeD (p, sgn)) j =
        if p.1.val < j ∧ j ≤ p.2.val then (if sgn then 1 else -1) else 0 := by
      intro j _
      dsimp only [kOfStep, makeD]
      have hterm : ∀ t : Fin paramL,
          (if t = p.1 then (if sgn then (1 : ℤ) else -1) else if t = p.2 then -(if sgn then (1 : ℤ) else -1) else 0) =
          (if t = p.1 then (if sgn then (1 : ℤ) else -1) else 0) +
          (if t = p.2 then -(if sgn then (1 : ℤ) else -1) else 0) := fun t => by
        by_cases h1 : t = p.1
        · subst h1; simp [ne_of_lt hplt]
        · simp [h1]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt_val : p.1.val < p.2.val := hplt
      split_ifs <;> omega
    dsimp only [uOfStep]
    rw [hk_val i.val (by omega), hk_val (i.val + 1) (by omega)]
    have hlt_val : p.1.val < p.2.val := hplt
    dsimp only [r, shiftV2]
    rw [paramA_def, paramB_def]
    cases sgn <;> split_ifs <;> omega
  have hfib_pair : ∀ (p : Fin paramL × Fin paramL) (hp : p ∈ Pairs) (sgn : Bool),
      fibMinW βD (uOfStep (makeD (p, sgn))) ≤
        if p.2.val - p.1.val = 1 then fD2 * (ZD1 βD) ^ paramL
        else if p.2.val - p.1.val = 2 then fD3 * (ZD1 βD) ^ paramL
        else if p.2.val - p.1.val = 3 then fD4 * (ZD1 βD) ^ paramL
        else if p.2.val - p.1.val = 4 then fD5 * (ZD1 βD) ^ paramL
        else (ZD1 βD) ^ paramL * (fB * fA * f35 ^ (p.2.val - p.1.val - 1)) := by
    intro p hp sgn
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hlt_val : p.1.val < p.2.val := hplt
    have hblock := fibMinW_block_eq βD p.1.val (m := p.2.val - p.1.val + 1) (by have := p.2.isLt; omega)
      (shiftV2 (p.2.val - p.1.val + 1)) (uOfStep (makeD (p, sgn))) sgn (hu_V2 p hplt sgn)
    split_ifs with h1 h2 h3 h4
    · have hr : p.2.val - p.1.val + 1 = 2 := by omega
      rw [hr] at hblock; rw [hblock]
      have hpow : (ZD1 βD) ^ (paramL - 2) * (ZD1 βD) ^ 2 = (ZD1 βD) ^ paramL := by rw [← pow_add]; congr 1; rw [paramL_def]
      calc (ZD1 βD) ^ (paramL - 2) * pairMinSum βD (shiftV2 2)
          ≤ (ZD1 βD) ^ (paramL - 2) * (fD2 * (ZD1 βD) ^ 2) := mul_le_mul_of_nonneg_left hfD2 (pow_nonneg hZD_pos.le _)
        _ = fD2 * ((ZD1 βD) ^ (paramL - 2) * (ZD1 βD) ^ 2) := by ring
        _ = fD2 * (ZD1 βD) ^ paramL := by rw [hpow]
    · have hr : p.2.val - p.1.val + 1 = 3 := by omega
      rw [hr] at hblock; rw [hblock]
      have hpow : (ZD1 βD) ^ (paramL - 3) * (ZD1 βD) ^ 3 = (ZD1 βD) ^ paramL := by rw [← pow_add]; congr 1; rw [paramL_def]
      calc (ZD1 βD) ^ (paramL - 3) * pairMinSum βD (shiftV2 3)
          ≤ (ZD1 βD) ^ (paramL - 3) * (fD3 * (ZD1 βD) ^ 3) := mul_le_mul_of_nonneg_left hfD3 (pow_nonneg hZD_pos.le _)
        _ = fD3 * ((ZD1 βD) ^ (paramL - 3) * (ZD1 βD) ^ 3) := by ring
        _ = fD3 * (ZD1 βD) ^ paramL := by rw [hpow]
    · have hr : p.2.val - p.1.val + 1 = 4 := by omega
      rw [hr] at hblock; rw [hblock]
      have hpow : (ZD1 βD) ^ (paramL - 4) * (ZD1 βD) ^ 4 = (ZD1 βD) ^ paramL := by rw [← pow_add]; congr 1; rw [paramL_def]
      calc (ZD1 βD) ^ (paramL - 4) * pairMinSum βD (shiftV2 4)
          ≤ (ZD1 βD) ^ (paramL - 4) * (fD4 * (ZD1 βD) ^ 4) := mul_le_mul_of_nonneg_left hfD4 (pow_nonneg hZD_pos.le _)
        _ = fD4 * ((ZD1 βD) ^ (paramL - 4) * (ZD1 βD) ^ 4) := by ring
        _ = fD4 * (ZD1 βD) ^ paramL := by rw [hpow]
    · have hr : p.2.val - p.1.val + 1 = 5 := by omega
      rw [hr] at hblock; rw [hblock]
      have hpow : (ZD1 βD) ^ (paramL - 5) * (ZD1 βD) ^ 5 = (ZD1 βD) ^ paramL := by rw [← pow_add]; congr 1; rw [paramL_def]
      calc (ZD1 βD) ^ (paramL - 5) * pairMinSum βD (shiftV2 5)
          ≤ (ZD1 βD) ^ (paramL - 5) * (fD5 * (ZD1 βD) ^ 5) := mul_le_mul_of_nonneg_left hfD5 (pow_nonneg hZD_pos.le _)
        _ = fD5 * ((ZD1 βD) ^ (paramL - 5) * (ZD1 βD) ^ 5) := by ring
        _ = fD5 * (ZD1 βD) ^ paramL := by rw [hpow]
    · let g : Fin paramL → ℝ := fun i =>
        if i = p.1 then fB else if i = p.2 then fA else if p.1.val < i.val ∧ i.val < p.2.val then f35 else 1
      have hg : ∀ i : Fin paramL, F1 βD (uOfStep (makeD (p, sgn)) i) ≤ g i * ZD1 βD := by
        intro i
        have hsi := hu_V2 p hplt sgn i
        dsimp only [g]
        by_cases hi1 : i = p.1
        · subst hi1
          have hin : p.1.val ≤ p.1.val ∧ p.1.val < p.1.val + (p.2.val - p.1.val + 1) := by omega
          rw [dite_eq_left_of_eq_true (eq_true hin)] at hsi
          simp only [ite_true]
          have hsh : shiftV2 (p.2.val - p.1.val + 1) ⟨p.1.val - p.1.val, by omega⟩ = (paramB : ℤ) := by
            dsimp only [shiftV2]; simp
          rw [hsh] at hsi
          cases sgn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsi
          · rw [hsi]; exact hfB
          · rw [hsi, F1_neg]; exact hfB
        · by_cases hi2 : i = p.2
          · subst hi2
            have hin : p.1.val ≤ p.2.val ∧ p.2.val < p.1.val + (p.2.val - p.1.val + 1) := by omega
            rw [dite_eq_left_of_eq_true (eq_true hin)] at hsi
            simp only [hi1, ite_false, ite_true]
            have hsh : shiftV2 (p.2.val - p.1.val + 1) ⟨p.2.val - p.1.val, by omega⟩ = -(paramA : ℤ) := by
              dsimp only [shiftV2]
              have hn0 : p.2.val - p.1.val ≠ 0 := by omega
              simp [hn0]
            rw [hsh] at hsi
            cases sgn <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_neg] at hsi
            · rw [hsi, F1_neg]; exact hfA
            · rw [hsi]; exact hfA
          · by_cases hmid : p.1.val < i.val ∧ i.val < p.2.val
            · have hin : p.1.val ≤ i.val ∧ i.val < p.1.val + (p.2.val - p.1.val + 1) := by omega
              rw [dite_eq_left_of_eq_true (eq_true hin)] at hsi
              simp only [hi1, hi2, hmid, and_self, ite_false, ite_true]
              have hsh : shiftV2 (p.2.val - p.1.val + 1) ⟨i.val - p.1.val, by omega⟩ = 35 := by
                dsimp only [shiftV2]; split_ifs <;> omega
              rw [hsh] at hsi
              cases sgn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsi
              · rw [hsi]; exact hf35
              · rw [hsi, F1_neg]; exact hf35
            · simp only [hi1, hi2, hmid, ite_false, one_mul]; exact F1_le_ZD1 βD _
      have hprod_g : ∏ i : Fin paramL, g i = fB * fA * f35 ^ (p.2.val - p.1.val - 1) := by
        have hne : p.1 ≠ p.2 := ne_of_lt hplt
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
        have gp1 : g p.1 = fB := by simp [g]
        have gp2 : g p.2 = fA := by simp [g, hne.symm]
        rw [gp1, gp2, ← mul_assoc]
        congr 1
        let Mid := Finset.univ.filter fun i : Fin paramL => p.1.val < i.val ∧ i.val < p.2.val
        have hprod_rest : ∏ i ∈ (Finset.univ.erase p.1).erase p.2, g i = ∏ _i ∈ Mid, f35 := by
          rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ.erase p.1).erase p.2)
            (fun i : Fin paramL => p.1.val < i.val ∧ i.val < p.2.val)]
          have h1' : ((Finset.univ.erase p.1).erase p.2).filter (fun i : Fin paramL => p.1.val < i.val ∧ i.val < p.2.val) = Mid := by
            ext i; simp only [Mid, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h
              refine ⟨⟨fun he => ?_, fun he => ?_⟩, h⟩
              · rw [he] at h; omega
              · rw [he] at h; omega
          have h2' : ∏ i ∈ ((Finset.univ.erase p.1).erase p.2).filter (fun i : Fin paramL => ¬ (p.1.val < i.val ∧ i.val < p.2.val)), g i = 1 :=
            Finset.prod_eq_one fun i hi => by
              rcases Finset.mem_filter.mp hi with ⟨he, hnot⟩
              have hne2 := (Finset.mem_erase.mp he).1
              have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
              dsimp only [g]; simp only [hne1, hne2, hnot, ite_false]
          rw [h1', h2', mul_one]
          refine Finset.prod_congr rfl fun i hi => by
            have hm := (Finset.mem_filter.mp hi).2
            have hne1 : i ≠ p.1 := fun h => by rw [h] at hm; omega
            have hne2 : i ≠ p.2 := fun h => by rw [h] at hm; omega
            dsimp only [g]; simp only [hne1, hne2, hm, and_self, ite_false, ite_true]
        rw [hprod_rest, Finset.prod_const]
        congr 1
        refine (Finset.card_bij (fun i _ => i.val - p.1.val - 1) ?_ ?_ ?_).trans (Finset.card_range _)
        · intro i hi; have hm := (Finset.mem_filter.mp hi).2; rw [Finset.mem_range]; omega
        · intro i1 hi1 i2 hi2 heq
          have h1' := (Finset.mem_filter.mp hi1).2; have h2' := (Finset.mem_filter.mp hi2).2
          exact Fin.ext (by omega)
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨⟨p.1.val + 1 + j, by have := p.2.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      exact (fibMinW_le_ratio_prod βD (uOfStep (makeD (p, sgn))) g hg).trans_eq (by rw [hprod_g])
  let termP : Fin paramL × Fin paramL → ℝ := fun p =>
    if p.2.val - p.1.val = 1 then fD2 * (ZD1 βD) ^ paramL
    else if p.2.val - p.1.val = 2 then fD3 * (ZD1 βD) ^ paramL
    else if p.2.val - p.1.val = 3 then fD4 * (ZD1 βD) ^ paramL
    else if p.2.val - p.1.val = 4 then fD5 * (ZD1 βD) ^ paramL
    else (ZD1 βD) ^ paramL * (fB * fA * f35 ^ (p.2.val - p.1.val - 1))
  have hsum_V2 : ∑ d ∈ KV2, fibMinW βD (uOfStep d) ≤ 2 * ∑ p ∈ Pairs, termP p := by
    calc ∑ d ∈ KV2, fibMinW βD (uOfStep d)
        ≤ ∑ d ∈ (Pairs ×ˢ (Finset.univ : Finset Bool)).image makeD, fibMinW βD (uOfStep d) :=
          Finset.sum_le_sum_of_subset_of_nonneg hV2_sub fun _ _ _ => fibMinW_nonneg βD _
      _ = ∑ t ∈ Pairs ×ˢ (Finset.univ : Finset Bool), fibMinW βD (uOfStep (makeD t)) :=
          Finset.sum_image (f := fun d => fibMinW βD (uOfStep d)) (fun x hx y hy hxy => hmakeD_inj hx hy hxy)
      _ = ∑ p ∈ Pairs, (fibMinW βD (uOfStep (makeD (p, true))) + fibMinW βD (uOfStep (makeD (p, false)))) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun p _ => by simp [add_comm]
      _ ≤ ∑ p ∈ Pairs, (2 * termP p) := Finset.sum_le_sum fun p hp => by
          have ht := hfib_pair p hp true; have hf := hfib_pair p hp false; dsimp only [termP]; linarith only [ht, hf]
      _ = 2 * ∑ p ∈ Pairs, termP p := (Finset.mul_sum _ _ _).symm
  have hcard_gap : ∀ g : ℕ, 1 ≤ g → g < paramL →
      (Pairs.filter fun p => p.2.val - p.1.val = g).card = paramL - g := by
    intro g hg1 hgL
    refine (Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_).trans (Finset.card_range _)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hgap⟩
      have hlt := (Finset.mem_filter.mp hpP).2
      have h2lt := p.2.isLt
      rw [Finset.mem_range]; omega
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_filter.mp hp1 with ⟨hP1, hg1'⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hP2, hg2'⟩
      have hlt1 : p1.1.val < p1.2.val := (Finset.mem_filter.mp hP1).2
      have hlt2 : p2.1.val < p2.2.val := (Finset.mem_filter.mp hP2).2
      exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
    · intro a ha; rw [Finset.mem_range] at ha
      exact ⟨(⟨a, by omega⟩, ⟨a + g, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show a < a + g; omega⟩, by dsimp only; omega⟩, rfl⟩
  let P1 := Pairs.filter fun p => p.2.val - p.1.val = 1
  let P2 := Pairs.filter fun p => p.2.val - p.1.val = 2
  let P3 := Pairs.filter fun p => p.2.val - p.1.val = 3
  let P4 := Pairs.filter fun p => p.2.val - p.1.val = 4
  let P5 := Pairs.filter fun p => 5 ≤ p.2.val - p.1.val
  have hPpart : ∑ p ∈ Pairs, termP p =
      (∑ p ∈ P1, termP p) + (∑ p ∈ P2, termP p) + (∑ p ∈ P3, termP p) + (∑ p ∈ P4, termP p) + (∑ p ∈ P5, termP p) := by
    have hd1 : Disjoint P1 P2 := by rw [Finset.disjoint_left]; intro p h1 h2; simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (P1 ∪ P2) P3 := by rw [Finset.disjoint_left]; intro p h1 h2; simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd3 : Disjoint (P1 ∪ P2 ∪ P3) P4 := by rw [Finset.disjoint_left]; intro p h1 h2; simp only [P1, P2, P3, P4, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd4 : Disjoint (P1 ∪ P2 ∪ P3 ∪ P4) P5 := by rw [Finset.disjoint_left]; intro p h1 h2; simp only [P1, P2, P3, P4, P5, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hu : P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5 = Pairs := by
      ext p; simp only [P1, P2, P3, P4, P5, Pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hlt
        have hv : p.1.val < p.2.val := hlt
        by_cases h1 : p.2.val - p.1.val = 1
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hlt, h1⟩)))
        · by_cases h2 : p.2.val - p.1.val = 2
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hlt, h2⟩)))
          · by_cases h3 : p.2.val - p.1.val = 3
            · exact Or.inl (Or.inl (Or.inr ⟨hlt, h3⟩))
            · by_cases h4 : p.2.val - p.1.val = 4
              · exact Or.inl (Or.inr ⟨hlt, h4⟩)
              · exact Or.inr ⟨hlt, by omega⟩
    rw [← hu, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hP1_eq : ∑ p ∈ P1, termP p = 63 * (fD2 * (ZD1 βD) ^ paramL) := by
    have ht : ∀ p ∈ P1, termP p = fD2 * (ZD1 βD) ^ paramL := fun p hp => by
      have h := (Finset.mem_filter.mp hp).2; dsimp only [termP]; simp only [h, ite_true]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, hcard_gap 1 (by omega) (by rw [paramL_def]; omega), nsmul_eq_mul, paramL_def]; norm_num
  have hP2_eq : ∑ p ∈ P2, termP p = 62 * (fD3 * (ZD1 βD) ^ paramL) := by
    have ht : ∀ p ∈ P2, termP p = fD3 * (ZD1 βD) ^ paramL := fun p hp => by
      have h := (Finset.mem_filter.mp hp).2; dsimp only [termP]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl ht, Finset.sum_const, hcard_gap 2 (by omega) (by rw [paramL_def]; omega), nsmul_eq_mul, paramL_def]; norm_num
  have hP3_eq : ∑ p ∈ P3, termP p = 61 * (fD4 * (ZD1 βD) ^ paramL) := by
    have ht : ∀ p ∈ P3, termP p = fD4 * (ZD1 βD) ^ paramL := fun p hp => by
      have h := (Finset.mem_filter.mp hp).2; dsimp only [termP]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl ht, Finset.sum_const, hcard_gap 3 (by omega) (by rw [paramL_def]; omega), nsmul_eq_mul, paramL_def]; norm_num
  have hP4_eq : ∑ p ∈ P4, termP p = 60 * (fD5 * (ZD1 βD) ^ paramL) := by
    have ht : ∀ p ∈ P4, termP p = fD5 * (ZD1 βD) ^ paramL := fun p hp => by
      have h := (Finset.mem_filter.mp hp).2; dsimp only [termP]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl ht, Finset.sum_const, hcard_gap 4 (by omega) (by rw [paramL_def]; omega), nsmul_eq_mul, paramL_def]; norm_num
  have hP5_le : ∑ p ∈ P5, termP p ≤ 59 * ((ZD1 βD) ^ paramL * (fB * fA * f35 ^ 4 / (1 - f35))) := by
    have hterm5 : ∀ p ∈ P5, termP p = (ZD1 βD) ^ paramL * (fB * fA * f35 ^ 4) * f35 ^ (p.2.val - p.1.val - 5) := by
      intro p hp
      have hge5 := (Finset.mem_filter.mp hp).2
      dsimp only [termP]
      split_ifs
      · omega
      · omega
      · omega
      · omega
      · have hexp : p.2.val - p.1.val - 1 = 4 + (p.2.val - p.1.val - 5) := by omega
        rw [hexp, pow_add]; ring
    rw [Finset.sum_congr rfl hterm5, ← Finset.mul_sum]
    let toAG : Fin paramL × Fin paramL → ℕ × ℕ := fun p => (p.1.val, p.2.val - p.1.val - 5)
    have hinj5 : Set.InjOn toAG (P5 : Set (Fin paramL × Fin paramL)) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
      dsimp only [toAG] at hf hs
      exact Prod.ext (Fin.ext hf) (Fin.ext (by omega))
    have hsum5_aux : ∀ N : ℕ, N = 59 → ∑ p ∈ P5, f35 ^ (p.2.val - p.1.val - 5) ≤ (N : ℝ) / (1 - f35) := by
      intro N hN
      have hsub5 : P5.image toAG ⊆ Finset.range N ×ˢ Finset.range N := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hge5 := (Finset.mem_filter.mp hp).2
        have hL2 : p.2.val < paramL := p.2.isLt
        have hL64 : paramL = 64 := paramL_def
        dsimp only [toAG]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      calc ∑ p ∈ P5, f35 ^ (p.2.val - p.1.val - 5)
          = ∑ q ∈ P5.image toAG, f35 ^ q.2 :=
            (Finset.sum_image (f := fun q : ℕ × ℕ => f35 ^ q.2) (fun x hx y hy hxy => hinj5 hx hy hxy)).symm
        _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, f35 ^ q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub5 fun _ _ _ => pow_nonneg hf35_nn _
        _ = (N : ℝ) * ∑ j ∈ Finset.range N, f35 ^ j := by
            rw [Finset.sum_product]; dsimp only
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (1 / (1 - f35)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
            have h1m : 0 < 1 - f35 := by linarith only [hf35_lt1]
            rw [le_div_iff₀ h1m]
            have hg := mul_geom_sum f35 N
            have hp : 0 ≤ f35 ^ N := pow_nonneg hf35_nn N
            linarith only [hg, hp]
        _ = (N : ℝ) / (1 - f35) := by ring
    have hsum5_le : ∑ p ∈ P5, f35 ^ (p.2.val - p.1.val - 5) ≤ 59 / (1 - f35) := by
      simpa using hsum5_aux 59 rfl
    calc (ZD1 βD) ^ paramL * (fB * fA * f35 ^ 4) * ∑ p ∈ P5, f35 ^ (p.2.val - p.1.val - 5)
        ≤ (ZD1 βD) ^ paramL * (fB * fA * f35 ^ 4) * (59 / (1 - f35)) :=
          mul_le_mul_of_nonneg_left hsum5_le (by positivity)
      _ = 59 * ((ZD1 βD) ^ paramL * (fB * fA * f35 ^ 4 / (1 - f35))) := by ring
  linarith only [hsum_V2, hPpart, hP1_eq, hP2_eq, hP3_eq, hP4_eq, hP5_le]

private theorem card_balanced_steps_paramL_aux (M m : ℕ) :
    ((Fintype.piFinset fun _ : Fin paramL => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
      fun d : Fin paramL → ℤ => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m)).card ≤
      (Nat.choose (63 + m) m) ^ 2 := by
  have hL64 : paramL = 64 := paramL_def
  let castF : (Fin paramL → ℤ) → (Fin (63 + 1) → ℤ) :=
    fun d j => d ⟨j.val, by have := j.isLt; omega⟩
  have hsum_eq : ∀ d : Fin paramL → ℤ, ∑ j : Fin (63 + 1), castF d j = ∑ i : Fin paramL, d i := fun d =>
    Finset.sum_bij (fun j _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin paramL))
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have htv_eq : ∀ d : Fin paramL → ℤ, ∑ j : Fin (63 + 1), (castF d j).natAbs = ∑ i : Fin paramL, (d i).natAbs := fun d =>
    Finset.sum_bij (fun j _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin paramL))
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hinj : Set.InjOn castF
      (((Fintype.piFinset fun _ : Fin paramL => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
        fun d => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m) : Finset _) : Set _) := by
    intro d1 _ d2 _ heq; funext i
    exact congrFun heq ⟨i.val, by have := i.isLt; omega⟩
  have hmaps : ∀ d ∈ (Fintype.piFinset fun _ : Fin paramL => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
        (fun d => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m)),
      castF d ∈ (Fintype.piFinset fun _ : Fin (63 + 1) => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
        (fun d => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdBox, hsum0, htv⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
    · exact Fintype.mem_piFinset.mp hdBox ⟨j.val, by have := j.isLt; omega⟩
    · rw [hsum_eq, hsum0]
    · rw [htv_eq, htv]
  exact (Finset.card_le_card_of_injOn castF hmaps hinj).trans (card_balanced_steps_le 63 m M)

private theorem card_balanced_steps_paramL (m : ℕ) :
    (Kbox.filter fun d : Fin paramL → ℤ => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m)).card ≤
      (Nat.choose (63 + m) m) ^ 2 :=
  card_balanced_steps_paramL_aux 324 m

private theorem regV4_bound {βD M4 : ℝ} (_hM4_pos : 0 ≤ M4)
    (hM4_1 : ∀ s : ℤ, (s = 14114 ∨ s = 14149 ∨ s = 14184 ∨ s = 14219) → F1 βD s ≤ M4 * ZD1 βD)
    (hM4_2 : ∀ s : ℤ, 28298 ≤ s.natAbs → F1 βD s ≤ M4 ^ 2 * ZD1 βD) :
    ∑ d ∈ Ksteps.filter (fun d => ∑ i : Fin paramL, (d i).natAbs = 4), fibMinW βD (uOfStep d) ≤
      (ZD1 βD) ^ paramL * (((Nat.choose 65 2 : ℕ) : ℝ) ^ 2 * M4 ^ 4) := by
  have hZD_pos : 0 < ZD1 βD := ZD1_pos βD
  let KV4 := Ksteps.filter fun d => ∑ i : Fin paramL, (d i).natAbs = 4
  have hpt : ∀ d ∈ KV4, fibMinW βD (uOfStep d) ≤ (ZD1 βD) ^ paramL * M4 ^ 4 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdK, htv4⟩
    rcases (Finset.mem_filter.mp hdK).2 with ⟨hsum0, _, _, _⟩
    have hk2 : ∀ j ≤ paramL, (kOfStep d j).natAbs ≤ 2 := fun j hj => by
      have h2 := two_mul_abs_le_kernelTV (kOfStep_zero d) (by rw [kOfStep_L, hsum0]) hj
      rw [kOfStep_TV] at h2; omega
    have hd_le2 : ∀ i : Fin paramL, (d i).natAbs ≤ 2 := fun i => by
      have hpos_neg_sum : (∑ j : Fin paramL, ((d j).toNat : ℤ)) - (∑ j : Fin paramL, ((-d j).toNat : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [show ∀ j, ((d j).toNat : ℤ) - ((-d j).toNat : ℤ) = d j from fun j => by omega]; exact hsum0
      have hpos_neg_add : (∑ j : Fin paramL, (d j).toNat) + (∑ j : Fin paramL, (-d j).toNat) = 4 := by
        rw [← Finset.sum_add_distrib]
        simp_rw [show ∀ j, (d j).toNat + (-d j).toNat = (d j).natAbs from fun j => by omega]; exact htv4
      have hadd_z : (∑ j : Fin paramL, ((d j).toNat : ℤ)) + (∑ j : Fin paramL, ((-d j).toNat : ℤ)) = 4 := by
        have := congrArg (Nat.cast (R := ℤ)) hpos_neg_add; push_cast at this; exact this
      have h1 : (d i).toNat ≤ ∑ j : Fin paramL, (d j).toNat :=
        Finset.single_le_sum (f := fun j => (d j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : (-d i).toNat ≤ ∑ j : Fin paramL, (-d j).toNat :=
        Finset.single_le_sum (f := fun j => (-d j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsp_z : (∑ j : Fin paramL, ((d j).toNat : ℤ)) = 2 := by omega
      have hsp : ∑ j : Fin paramL, (d j).toNat = 2 := by
        have : ((∑ j : Fin paramL, (d j).toNat : ℕ) : ℤ) = 2 := by push_cast; exact hsp_z
        exact_mod_cast this
      omega
    have hg : ∀ i : Fin paramL, F1 βD (uOfStep d i) ≤ M4 ^ (d i).natAbs * ZD1 βD := by
      intro i
      have hdi2 := hd_le2 i
      have hki := hk2 i.val (by omega)
      have hki1 := hk2 (i.val + 1) (by omega)
      have hstep_i := kOfStep_step d i
      by_cases h0 : (d i).natAbs = 0
      · rw [h0, pow_zero, one_mul]; exact F1_le_ZD1 βD _
      · by_cases h1 : (d i).natAbs = 1
        · rw [h1, pow_one]
          have h4vals : uOfStep d i = 14114 ∨ uOfStep d i = 14149 ∨ uOfStep d i = 14184 ∨ uOfStep d i = 14219 ∨
              -uOfStep d i = 14114 ∨ -uOfStep d i = 14149 ∨ -uOfStep d i = 14184 ∨ -uOfStep d i = 14219 := by
            dsimp only [uOfStep]; rw [paramA_def, paramB_def]; omega
          rcases h4vals with h | h | h | h | h | h | h | h
          · exact hM4_1 _ (Or.inl h)
          · exact hM4_1 _ (Or.inr (Or.inl h))
          · exact hM4_1 _ (Or.inr (Or.inr (Or.inl h)))
          · exact hM4_1 _ (Or.inr (Or.inr (Or.inr h)))
          · rw [← F1_neg]; exact hM4_1 _ (Or.inl h)
          · rw [← F1_neg]; exact hM4_1 _ (Or.inr (Or.inl h))
          · rw [← F1_neg]; exact hM4_1 _ (Or.inr (Or.inr (Or.inl h)))
          · rw [← F1_neg]; exact hM4_1 _ (Or.inr (Or.inr (Or.inr h)))
        · have h2 : (d i).natAbs = 2 := by omega
          rw [h2]
          have hge : 28298 ≤ (uOfStep d i).natAbs := by
            dsimp only [uOfStep]; rw [paramA_def, paramB_def]; omega
          exact hM4_2 _ hge
    have hprod : ∏ i : Fin paramL, M4 ^ (d i).natAbs = M4 ^ 4 := by
      rw [Finset.prod_pow_eq_pow_sum, htv4]
    exact (fibMinW_le_ratio_prod βD (uOfStep d) (fun i => M4 ^ (d i).natAbs) hg).trans_eq (by rw [hprod])
  have hcard4 : KV4.card ≤ (Nat.choose 65 2) ^ 2 := by
    have hsub : KV4 ⊆ Kbox.filter (fun d => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * 2)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdK, htv4⟩
      rcases Finset.mem_filter.mp hdK with ⟨hdBox, hsum0, _, _, _⟩
      exact Finset.mem_filter.mpr ⟨hdBox, hsum0, by omega⟩
    exact (Finset.card_le_card hsub).trans (card_balanced_steps_paramL 2)
  have hcr : (KV4.card : ℝ) ≤ ((Nat.choose 65 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard4
  calc ∑ d ∈ KV4, fibMinW βD (uOfStep d)
      ≤ ∑ _d ∈ KV4, (ZD1 βD) ^ paramL * M4 ^ 4 := Finset.sum_le_sum hpt
    _ = (KV4.card : ℝ) * ((ZD1 βD) ^ paramL * M4 ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.choose 65 2 : ℕ) : ℝ) ^ 2 * ((ZD1 βD) ^ paramL * M4 ^ 4) :=
          mul_le_mul_of_nonneg_right hcr (by positivity)
    _ = (ZD1 βD) ^ paramL * (((Nat.choose 65 2 : ℕ) : ℝ) ^ 2 * M4 ^ 4) := by ring

private theorem regVmid_bound {βD rhoMid : ℝ} (hrhoMid_pos : 0 < rhoMid)
    (hrhoMid : ∀ (k : ℕ) (s : ℤ), 1 ≤ k → 13834 * (k : ℤ) ≤ (s.natAbs : ℤ) → F1 βD s ≤ rhoMid ^ k * ZD1 βD) :
    ∑ d ∈ Ksteps.filter (fun d => 6 ≤ ∑ i : Fin paramL, (d i).natAbs ∧ ∑ i : Fin paramL, (d i).natAbs ≤ 20),
      fibMinW βD (uOfStep d) ≤
    (ZD1 βD) ^ paramL * ∑ m ∈ Finset.Icc 3 10, ((Nat.choose (63 + m) m : ℕ) : ℝ) ^ 2 * rhoMid ^ (2 * m) := by
  have hZD_pos : 0 < ZD1 βD := ZD1_pos βD
  let KVmid := Ksteps.filter fun d => 6 ≤ ∑ i : Fin paramL, (d i).natAbs ∧ ∑ i : Fin paramL, (d i).natAbs ≤ 20
  have hmapsM : ∀ d ∈ KVmid, (∑ i : Fin paramL, (d i).natAbs) / 2 ∈ Finset.Icc 3 10 := fun d hd => by
    have h := (Finset.mem_filter.mp hd).2; rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmapsM, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hpt : ∀ d ∈ KVmid.filter (fun d => (∑ i : Fin paramL, (d i).natAbs) / 2 = m),
      fibMinW βD (uOfStep d) ≤ (ZD1 βD) ^ paramL * rhoMid ^ (2 * m) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdM, hdiv⟩
    rcases Finset.mem_filter.mp hdM with ⟨hdK, hbounds⟩
    rcases (Finset.mem_filter.mp hdK).2 with ⟨hsum0, _, _, ⟨t, ht⟩⟩
    have htv_eq : ∑ i : Fin paramL, (d i).natAbs = 2 * m := by omega
    have hk10 : ∀ j ≤ paramL, (kOfStep d j).natAbs ≤ 10 := fun j hj => by
      have h2 := two_mul_abs_le_kernelTV (kOfStep_zero d) (by rw [kOfStep_L, hsum0]) hj
      rw [kOfStep_TV] at h2; omega
    have hg : ∀ i : Fin paramL, F1 βD (uOfStep d i) ≤ rhoMid ^ (d i).natAbs * ZD1 βD := by
      intro i
      by_cases h0 : (d i).natAbs = 0
      · rw [h0, pow_zero, one_mul]; exact F1_le_ZD1 βD _
      · have hge : 13834 * ((d i).natAbs : ℤ) ≤ ((uOfStep d i).natAbs : ℤ) := by
          have hki := hk10 i.val (by omega)
          have hstep := kOfStep_step d i
          dsimp only [uOfStep]; rw [paramA_def, paramB_def]; simp only [Nat.cast_ofNat]
          have hrew : kOfStep d i.val * 14149 - kOfStep d (i.val + 1) * 14184 =
              -(d i) * 14184 - 35 * kOfStep d i.val := by linarith only [hstep]
          rw [hrew]; omega
        exact hrhoMid (d i).natAbs (uOfStep d i) (by omega) hge
    have hprod : ∏ i : Fin paramL, rhoMid ^ (d i).natAbs = rhoMid ^ (2 * m) := by
      rw [Finset.prod_pow_eq_pow_sum, htv_eq]
    exact (fibMinW_le_ratio_prod βD (uOfStep d) (fun i => rhoMid ^ (d i).natAbs) hg).trans_eq (by rw [hprod])
  have hcardM : (KVmid.filter (fun d => (∑ i : Fin paramL, (d i).natAbs) / 2 = m)).card ≤ (Nat.choose (63 + m) m) ^ 2 := by
    have hsub : KVmid.filter (fun d => (∑ i : Fin paramL, (d i).natAbs) / 2 = m) ⊆
        Kbox.filter (fun d => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdM, hdiv⟩
      rcases Finset.mem_filter.mp hdM with ⟨hdK, _⟩
      rcases Finset.mem_filter.mp hdK with ⟨hdBox, hsum0, _, _, ⟨t, ht⟩⟩
      exact Finset.mem_filter.mpr ⟨hdBox, hsum0, by omega⟩
    exact (Finset.card_le_card hsub).trans (card_balanced_steps_paramL m)
  have hcr : ((KVmid.filter (fun d => (∑ i : Fin paramL, (d i).natAbs) / 2 = m)).card : ℝ) ≤
      ((Nat.choose (63 + m) m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcardM
  calc ∑ d ∈ KVmid.filter (fun d => (∑ i : Fin paramL, (d i).natAbs) / 2 = m), fibMinW βD (uOfStep d)
      ≤ ∑ _d ∈ KVmid.filter (fun d => (∑ i : Fin paramL, (d i).natAbs) / 2 = m),
          (ZD1 βD) ^ paramL * rhoMid ^ (2 * m) := Finset.sum_le_sum hpt
    _ = ((KVmid.filter (fun d => (∑ i : Fin paramL, (d i).natAbs) / 2 = m)).card : ℝ) *
          ((ZD1 βD) ^ paramL * rhoMid ^ (2 * m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.choose (63 + m) m : ℕ) : ℝ) ^ 2 * ((ZD1 βD) ^ paramL * rhoMid ^ (2 * m)) :=
          mul_le_mul_of_nonneg_right hcr (by positivity)
    _ = (ZD1 βD) ^ paramL * (((Nat.choose (63 + m) m : ℕ) : ℝ) ^ 2 * rhoMid ^ (2 * m)) := by ring

private theorem regVhi_bound {βD rho22 : ℝ} (hrho22_pos : 0 < rho22) (hrho22_le : rho22 ≤ 1 / 6)
    (hrho22 : ∀ (k : ℕ) (s : ℤ), 1 ≤ k → 8514 * (k : ℤ) ≤ (s.natAbs : ℤ) → F1 βD s ≤ rho22 ^ k * ZD1 βD) :
    ∑ d ∈ Ksteps.filter (fun d => 22 ≤ ∑ i : Fin paramL, (d i).natAbs), fibMinW βD (uOfStep d) ≤
      (ZD1 βD) ^ paramL * ((6 * rho22) ^ 22 * (7 / 5 : ℝ) ^ 64) := by
  have hZD_pos : 0 < ZD1 βD := ZD1_pos βD
  let KVhi := Ksteps.filter fun d => 22 ≤ ∑ i : Fin paramL, (d i).natAbs
  have hpt : ∀ d ∈ KVhi, fibMinW βD (uOfStep d) ≤ (ZD1 βD) ^ paramL * rho22 ^ (∑ i : Fin paramL, (d i).natAbs) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdK, _⟩
    rcases (Finset.mem_filter.mp hdK).2 with ⟨_, hk162, _, _⟩
    have hg : ∀ i : Fin paramL, F1 βD (uOfStep d i) ≤ rho22 ^ (d i).natAbs * ZD1 βD := by
      intro i
      by_cases h0 : (d i).natAbs = 0
      · rw [h0, pow_zero, one_mul]; exact F1_le_ZD1 βD _
      · have hge : 8514 * ((d i).natAbs : ℤ) ≤ ((uOfStep d i).natAbs : ℤ) := by
          have hki := abs_le.mp (hk162 i.val (by omega))
          have hstep := kOfStep_step d i
          dsimp only [uOfStep]; rw [paramA_def, paramB_def]; simp only [Nat.cast_ofNat]
          have hrew : kOfStep d i.val * 14149 - kOfStep d (i.val + 1) * 14184 =
              -(d i) * 14184 - 35 * kOfStep d i.val := by linarith only [hstep]
          rw [hrew]; omega
        exact hrho22 (d i).natAbs (uOfStep d i) (by omega) hge
    have hprod : ∏ i : Fin paramL, rho22 ^ (d i).natAbs = rho22 ^ (∑ i : Fin paramL, (d i).natAbs) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    exact (fibMinW_le_ratio_prod βD (uOfStep d) (fun i => rho22 ^ (d i).natAbs) hg).trans_eq (by rw [hprod])
  have hsub : KVhi ⊆ Kbox.filter (fun d => 22 ≤ ∑ i : Fin paramL, (d i).natAbs) := fun d hd => by
    rcases Finset.mem_filter.mp hd with ⟨hdK, h22⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hdK).1, h22⟩
  have hch := chernoff_l1_tail (L := paramL) (M := 324) (V0 := 22) (u := 1 / 6) hrho22_pos hrho22_le (by norm_num)
  have hrew_ch : (rho22 / (1 / 6 : ℝ)) ^ 22 * ((1 + (1 / 6 : ℝ)) / (1 - (1 / 6 : ℝ))) ^ paramL =
      (6 * rho22) ^ 22 * (7 / 5 : ℝ) ^ 64 := by
    rw [paramL_def]; norm_num; ring
  rw [hrew_ch] at hch
  calc ∑ d ∈ KVhi, fibMinW βD (uOfStep d)
      ≤ ∑ d ∈ KVhi, (ZD1 βD) ^ paramL * rho22 ^ (∑ i : Fin paramL, (d i).natAbs) := Finset.sum_le_sum hpt
    _ = (ZD1 βD) ^ paramL * ∑ d ∈ KVhi, rho22 ^ (∑ i : Fin paramL, (d i).natAbs) := (Finset.mul_sum _ _ _).symm
    _ ≤ (ZD1 βD) ^ paramL * ∑ d ∈ Kbox.filter (fun d => 22 ≤ ∑ i : Fin paramL, (d i).natAbs),
          rho22 ^ (∑ i : Fin paramL, (d i).natAbs) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hrho22_pos.le _) (by positivity)
    _ ≤ (ZD1 βD) ^ paramL * ((6 * rho22) ^ 22 * (7 / 5 : ℝ) ^ 64) :=
        mul_le_mul_of_nonneg_left hch (by positivity)


theorem ZDiff_c3eAlphabet_master_lower_bound {βD : ℝ} (hβ : 0 < βD)
    {fD2 fD3 fD4 fD5 fB fA f35 M4 rhoMid rho22 : ℝ}
    (hfD2 : pairMinSum βD (shiftV2 2) ≤ fD2 * (ZD1 βD) ^ 2)
    (hfD3 : pairMinSum βD (shiftV2 3) ≤ fD3 * (ZD1 βD) ^ 3)
    (hfD4 : pairMinSum βD (shiftV2 4) ≤ fD4 * (ZD1 βD) ^ 4)
    (hfD5 : pairMinSum βD (shiftV2 5) ≤ fD5 * (ZD1 βD) ^ 5)
    (hfB : F1 βD (paramB : ℤ) ≤ fB * ZD1 βD)
    (hfA : F1 βD (paramA : ℤ) ≤ fA * ZD1 βD)
    (hf35 : F1 βD 35 ≤ f35 * ZD1 βD) (hf35_lt1 : f35 < 1)
    (hM4_pos : 0 ≤ M4)
    (hM4_1 : ∀ s : ℤ, (s = 14114 ∨ s = 14149 ∨ s = 14184 ∨ s = 14219) → F1 βD s ≤ M4 * ZD1 βD)
    (hM4_2 : ∀ s : ℤ, 28298 ≤ s.natAbs → F1 βD s ≤ M4 ^ 2 * ZD1 βD)
    (hrhoMid_pos : 0 < rhoMid)
    (hrhoMid : ∀ (k : ℕ) (s : ℤ), 1 ≤ k → 13834 * (k : ℤ) ≤ (s.natAbs : ℤ) → F1 βD s ≤ rhoMid ^ k * ZD1 βD)
    (hrho22_pos : 0 < rho22) (hrho22_le : rho22 ≤ 1 / 6)
    (hrho22 : ∀ (k : ℕ) (s : ℤ), 1 ≤ k → 8514 * (k : ℤ) ≤ (s.natAbs : ℤ) → F1 βD s ≤ rho22 ^ k * ZD1 βD) :
    (ZD1 βD) ^ paramL * (1 - (63 * fD2 + 62 * fD3 + 61 * fD4 + 60 * fD5 +
      59 * (fB * fA * f35 ^ 4 / (1 - f35)) +
      (1 / 2 : ℝ) * ((Nat.choose 65 2 : ℕ) : ℝ) ^ 2 * M4 ^ 4 +
      (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 3 10, ((Nat.choose (63 + m) m : ℕ) : ℝ) ^ 2 * rhoMid ^ (2 * m)) +
      (1 / 2 : ℝ) * (6 * rho22) ^ 22 * (7 / 5 : ℝ) ^ 64)) ≤ ZDiff c3eAlphabet βD := by
  have hbase := ZDiff_c3eAlphabet_ge_pairwise_min hβ.le
  refine le_trans ?_ hbase
  let Dall := Fintype.piFinset fun _ : Fin paramL => M1 - M1
  let wD : (Fin paramL → ℤ) → ℝ := fun z => ∏ i : Fin paramL, Real.exp (-βD * (cD1Nat (z i) : ℝ))
  let Coll := (Dall ×ˢ Dall).filter fun p => p.1 ≠ p.2 ∧ geomProj paramA paramB paramL p.1 = geomProj paramA paramB paramL p.2
  have hstep_exists : ∀ p ∈ Coll, ∃ d ∈ Ksteps, ∀ i : Fin paramL, p.1 i - p.2 i = uOfStep d i := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hne, hproj⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    have hker : geomProj paramA paramB paramL (fun i => p.1 i - p.2 i) = 0 := by
      rw [geomProj_sub, hproj, sub_self]
    rcases kernel_basis_exists coprime_paramAB (fun i => p.1 i - p.2 i) hker with ⟨k, hk0, hkL, hku⟩
    have hu_bd : ∀ i : Fin paramL, |k i.val * (paramA : ℤ) - k (i.val + 1) * (paramB : ℤ)| ≤ 71500 := by
      intro i
      rw [← hku i]
      rcases Finset.mem_sub.mp (Fintype.mem_piFinset.mp h1 i) with ⟨a1, ha1, b1, hb1, hab1⟩
      rcases Finset.mem_sub.mp (Fintype.mem_piFinset.mp h2 i) with ⟨a2, ha2, b2, hb2, hab2⟩
      have hM1a := M1_bounds ha1; have hM1b := M1_bounds hb1
      have hM2a := M1_bounds ha2; have hM2b := M1_bounds hb2
      rw [← hab1, ← hab2, abs_le]; omega
    have hk162 := c3e_kernel_coord_le_162 hk0 hkL hu_bd
    let d : Fin paramL → ℤ := fun i => k (i.val + 1) - k i.val
    have hk_eq : ∀ j ≤ paramL, kOfStep d j = k j := by
      intro j hj
      induction j with
      | zero => rw [kOfStep_zero, hk0]
      | succ m ih =>
        have hmL : m < paramL := by omega
        have := kOfStep_step d ⟨m, hmL⟩
        dsimp only [d] at this
        linarith only [this, ih (by omega)]
    have hsum0 : ∑ i : Fin paramL, d i = 0 := by rw [← kOfStep_L, hk_eq paramL le_rfl, hkL]
    have heven : 2 ∣ ∑ i : Fin paramL, (d i).natAbs := by
      rw [← kOfStep_TV]; exact kernelTV_even (kOfStep_zero d) (by rw [kOfStep_L, hsum0])
    have htv_pos : 2 ≤ ∑ i : Fin paramL, (d i).natAbs := by
      have hne0 : ∑ i : Fin paramL, (d i).natAbs ≠ 0 := by
        intro h0
        have hall0 : ∀ i : Fin paramL, d i = 0 := fun i => by
          have := Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i); omega
        have hk0all : ∀ j ≤ paramL, k j = 0 := fun j hj => by
          rw [← hk_eq j hj]; dsimp only [kOfStep]; exact Finset.sum_eq_zero fun i _ => hall0 i
        apply hne; funext i
        have hu := hku i; rw [hk0all i.val (by omega), hk0all (i.val + 1) (by omega)] at hu; omega
      rcases heven with ⟨t, ht⟩; omega
    refine ⟨d, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_,
      hsum0, fun j hj => by rw [hk_eq j hj]; exact hk162 j hj, htv_pos, heven⟩, fun i => ?_⟩
    · have h1 := abs_le.mp (hk162 i.val (by omega))
      have h2 := abs_le.mp (hk162 (i.val + 1) (by omega))
      dsimp only [d]; omega
    · dsimp only [uOfStep]; rw [hk_eq i.val (by omega), hk_eq (i.val + 1) (by omega)]; exact hku i
  choose dOf hdOfMem hdOfEq using fun (p : (Fin paramL → ℤ) × (Fin paramL → ℤ)) (hp : p ∈ Coll) => hstep_exists p hp
  let toD : ((Fin paramL → ℤ) × (Fin paramL → ℤ)) → (Fin paramL → ℤ) :=
    fun p => if h : p ∈ Coll then dOf p h else fun _ => 0
  have hmaps : ∀ p ∈ Coll, toD p ∈ Ksteps := fun p hp => by simp only [toD, hp, dite_true]; exact hdOfMem p hp
  have htot_step : ∑ p ∈ Coll, min (wD p.1) (wD p.2) ≤ ∑ d ∈ Ksteps, fibMinW βD (uOfStep d) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun d _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_min
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpC, hto⟩
    simp only [toD, hpC, dite_true] at hto
    rw [← hto]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpC).1, hdOfEq p hpC⟩
  let KV2 := Ksteps.filter fun d => ∑ i : Fin paramL, (d i).natAbs = 2
  let KV4 := Ksteps.filter fun d => ∑ i : Fin paramL, (d i).natAbs = 4
  let KVmid := Ksteps.filter fun d => 6 ≤ ∑ i : Fin paramL, (d i).natAbs ∧ ∑ i : Fin paramL, (d i).natAbs ≤ 20
  let KVhi := Ksteps.filter fun d => 22 ≤ ∑ i : Fin paramL, (d i).natAbs
  have hKpart : ∑ d ∈ Ksteps, fibMinW βD (uOfStep d) =
      (∑ d ∈ KV2, fibMinW βD (uOfStep d)) + (∑ d ∈ KV4, fibMinW βD (uOfStep d)) +
      (∑ d ∈ KVmid, fibMinW βD (uOfStep d)) + (∑ d ∈ KVhi, fibMinW βD (uOfStep d)) := by
    have hd1 : Disjoint KV2 KV4 := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [KV2, KV4, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (KV2 ∪ KV4) KVmid := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [KV2, KV4, KVmid, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd3 : Disjoint (KV2 ∪ KV4 ∪ KVmid) KVhi := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [KV2, KV4, KVmid, KVhi, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hu : KV2 ∪ KV4 ∪ KVmid ∪ KVhi = Ksteps := by
      ext d; simp only [KV2, KV4, KVmid, KVhi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hK
        rcases (Finset.mem_filter.mp hK).2 with ⟨_, _, hge2, ⟨t, ht⟩⟩
        by_cases h2 : t = 1
        · exact Or.inl (Or.inl (Or.inl ⟨hK, by omega⟩))
        · by_cases h4 : t = 2
          · exact Or.inl (Or.inl (Or.inr ⟨hK, by omega⟩))
          · by_cases hm : t ≤ 10
            · exact Or.inl (Or.inr ⟨hK, by omega⟩)
            · exact Or.inr ⟨hK, by omega⟩
    rw [← hu, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hR2 := regV2_bound hfD2 hfD3 hfD4 hfD5 hfB hfA hf35 hf35_lt1
  have hR4 := regV4_bound hM4_pos hM4_1 hM4_2
  have hRm := regVmid_bound hrhoMid_pos hrhoMid
  have hRh := regVhi_bound hrho22_pos hrho22_le hrho22
  linarith only [htot_step, hKpart, hR2, hR4, hRm, hRh]

end C3eDual

end
