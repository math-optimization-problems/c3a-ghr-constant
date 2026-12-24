module

public import C3eDual.Alphabet
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section

namespace C3eDual

open scoped Pointwise BigOperators

private theorem sum_nonGap_pow_eq {y : ℝ} (hy1 : y ≠ 1) {N : ℕ} (hN : 12 ≤ N) :
    ∑ q ∈ (Finset.range N).filter (fun q => isGap q = false), y ^ q =
      (1 - y ^ N) / (1 - y) - (y ^ 1 + y ^ 2 + y ^ 3 + y ^ 6 + y ^ 7 + y ^ 11) := by
  let Qset : Finset ℕ := (Finset.range N).filter fun q => isGap q = false
  let gapFin : Finset ℕ := {1, 2, 3, 6, 7, 11}
  have hdisj : Disjoint Qset gapFin := by
    rw [Finset.disjoint_left]
    intro x hxQ hxG
    have hx1 := (Finset.mem_filter.mp hxQ).2
    have hx2 : isGap x = true := by
      simp only [gapFin, Finset.mem_insert, Finset.mem_singleton] at hxG
      rcases hxG with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [isGap_def]; decide)
    exact Bool.false_ne_true (hx1.symm.trans hx2)
  have hunion : Qset ∪ gapFin = Finset.range N := by
    ext x
    simp only [Finset.mem_union, Qset, Finset.mem_filter, Finset.mem_range, gapFin,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hx, _⟩ | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
    · intro hx
      by_cases hg : isGap x = false
      · exact Or.inl ⟨hx, hg⟩
      · right
        have hgt : isGap x = true := Bool.eq_true_of_not_eq_false hg
        rw [isGap_def] at hgt
        simp only [Bool.or_eq_true, beq_iff_eq] at hgt
        tauto
  have hpart : (∑ q ∈ Qset, y ^ q) + (∑ g ∈ gapFin, y ^ g) = ∑ q ∈ Finset.range N, y ^ q := by
    rw [← Finset.sum_union hdisj, hunion]
  have hgap_sum : ∑ g ∈ gapFin, y ^ g = y ^ 1 + y ^ 2 + y ^ 3 + y ^ 6 + y ^ 7 + y ^ 11 := by
    simp [gapFin]; ring
  have hgeom : ∑ q ∈ Finset.range N, y ^ q = (1 - y ^ N) / (1 - y) := by
    have h1my : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
    rw [eq_div_iff h1my]
    have hid : (y - 1) * ∑ q ∈ Finset.range N, y ^ q = y ^ N - 1 := mul_geom_sum y N
    linarith
  linarith

private theorem sum_nonGap_pow_le {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {N : ℕ} (hN : 12 ≤ N) :
    ∑ q ∈ (Finset.range N).filter (fun q => isGap q = false), y ^ q ≤
      1 / (1 - y) - (y ^ 1 + y ^ 2 + y ^ 3 + y ^ 6 + y ^ 7 + y ^ 11) := by
  rw [sum_nonGap_pow_eq (ne_of_lt hy1) hN]
  have h1my : 0 < 1 - y := by linarith
  have hdiv : (1 - y ^ N) / (1 - y) ≤ 1 / (1 - y) := by
    rw [div_le_div_iff_of_pos_right h1my]
    have : 0 ≤ y ^ N := pow_nonneg hy0.le N
    linarith
  linarith

private theorem ZS1_upper_bound_aux {βS : ℝ} (hβ : 0 < βS) (Qmax : ℕ) (hQmax : 1000 ≤ Qmax) :
    let y1 := Real.exp (-βS * (paramW1 : ℝ))
    let y2 := Real.exp (-βS * (paramW2 : ℝ))
    ZS1 βS ≤ (∑ r ∈ range72, y1 ^ s1Star r) *
      (1 / (1 - y2) - (y2 ^ 1 + y2 ^ 2 + y2 ^ 3 + y2 ^ 6 + y2 ^ 7 + y2 ^ 11)) := by
  intro y1 y2
  have hy2_lt1 : y2 < 1 := by
    dsimp only [y2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith
  have hy2_pos : 0 < y2 := Real.exp_pos _
  let Rset : Finset ℕ := range72
  let Qset : Finset ℕ := (Finset.range Qmax).filter fun q => isGap q = false
  have hcanon : ∀ s ∈ M1 + M1, ∃ r ∈ Rset, ∃ q ∈ Qset,
      (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * q = s ∧
      Real.exp (-βS * (cS1Nat s : ℝ)) ≤ y1 ^ s1Star r * y2 ^ q := by
    intro s hs
    rcases cS1Nat_witness hs with ⟨u, v, hu, hv, huv, hcost⟩
    rw [mem_S0Sum_iff, paramU_def] at hu hv
    rcases s1_canonical_lower_bound hu.2 hv.2 with ⟨q, hqg, hval, hle⟩
    have hr72 : u % 72 < 72 := Nat.mod_lt u (by omega)
    have hq_lt : q < Qmax := by
      rw [paramA1_def, paramB1_def] at hval
      omega
    refine ⟨u % 72, mem_range72_iff.mpr hr72, q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hqg⟩, ?_, ?_⟩
    · have : ((paramA1 * s1Star (u % 72) + paramB1 * q : ℕ) : ℤ) = ((paramA1 * u + paramB1 * v : ℕ) : ℤ) := by
        exact_mod_cast hval
      push_cast at this; linarith
    · have hexp : y1 ^ s1Star (u % 72) * y2 ^ q =
          Real.exp (-βS * ((paramW1 * s1Star (u % 72) + paramW2 * q : ℕ) : ℝ)) := by
        dsimp only [y1, y2]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hexp]
      apply Real.exp_le_exp.mpr
      have hle_r : ((paramW1 * s1Star (u % 72) + paramW2 * q : ℕ) : ℝ) ≤ (cS1Nat s : ℝ) := by
        rw [← hcost]; exact_mod_cast hle
      nlinarith
  choose rOf hrMem qOf hqMem hvalOf hwtOf using fun (s : ℤ) (hs : s ∈ M1 + M1) => hcanon s hs
  let toPair : ℤ → ℕ × ℕ := fun s => if h : s ∈ M1 + M1 then (rOf s h, qOf s h) else (0, 0)
  have hinj : Set.InjOn toPair ((M1 + M1 : Finset ℤ) : Set ℤ) := by
    intro s1 hs1 s2 hs2 heq
    have h1 := Finset.mem_coe.mp hs1
    have h2 := Finset.mem_coe.mp hs2
    simp only [toPair, h1, h2, dite_true, Prod.mk.injEq] at heq
    have hv1 := hvalOf s1 h1
    have hv2 := hvalOf s2 h2
    rw [heq.1, heq.2] at hv1
    linarith
  have hsum_le : ZS1 βS ≤ ∑ p ∈ Rset ×ˢ Qset, y1 ^ s1Star p.1 * y2 ^ p.2 := by
    rw [ZS1_def]
    calc ∑ s ∈ M1 + M1, Real.exp (-βS * (cS1Nat s : ℝ))
        ≤ ∑ s ∈ M1 + M1, y1 ^ s1Star (toPair s).1 * y2 ^ (toPair s).2 := by
          refine Finset.sum_le_sum fun s hs => ?_
          simp only [toPair, hs, dite_true]; exact hwtOf s hs
      _ = ∑ p ∈ (M1 + M1).image toPair, y1 ^ s1Star p.1 * y2 ^ p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => y1 ^ s1Star p.1 * y2 ^ p.2)
            (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ p ∈ Rset ×ˢ Qset, y1 ^ s1Star p.1 * y2 ^ p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
          simp only [toPair, hs, dite_true, Finset.mem_product]
          exact ⟨hrMem s hs, hqMem s hs⟩
  have hprod : ∑ p ∈ Rset ×ˢ Qset, y1 ^ s1Star p.1 * y2 ^ p.2 =
      (∑ r ∈ Rset, y1 ^ s1Star r) * (∑ q ∈ Qset, y2 ^ q) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum Qset (fun q => y2 ^ q) (y1 ^ s1Star r)).symm
  have hQ_ub := sum_nonGap_pow_le hy2_pos hy2_lt1 (by omega : 12 ≤ Qmax)
  have hfac_nn : 0 ≤ ∑ r ∈ Rset, y1 ^ s1Star r := Finset.sum_nonneg fun _ _ => by positivity
  exact hsum_le.trans (by rw [hprod]; exact mul_le_mul_of_nonneg_left hQ_ub hfac_nn)

theorem ZS1_upper_bound {βS : ℝ} (hβ : 0 < βS) :
    let y1 := Real.exp (-βS * (paramW1 : ℝ))
    let y2 := Real.exp (-βS * (paramW2 : ℝ))
    ZS1 βS ≤ (∑ r ∈ range72, y1 ^ s1Star r) *
      (1 / (1 - y2) - (y2 ^ 1 + y2 ^ 2 + y2 ^ 3 + y2 ^ 6 + y2 ^ 7 + y2 ^ 11)) :=
  ZS1_upper_bound_aux hβ 1000 le_rfl

theorem Whi_subset : Whi ⊆ M1 + M1 := by
  intro z hz
  rw [Whi_def] at hz
  rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
  rw [W303_def] at hw
  rcases Finset.mem_image₂.mp hw with ⟨r, hr, u, hu, rfl⟩
  have hr72 : r < 72 := mem_range72_iff.mp hr
  rcases Finset.mem_filter.mp hu with ⟨huS, hu303⟩
  rw [M1_add_M1_eq]
  have hr_mem : s1Star r ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by rw [s1Star_def]; split_ifs <;> omega, isGap_s1Star_false hr72⟩
  have hu197_mem : u + 197 ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩
  refine Finset.mem_image₂.mpr ⟨s1Star r, hr_mem, u + 197, hu197_mem, ?_⟩
  rw [paramB_eq]; push_cast; ring

theorem Wlo_subset : Wlo ⊆ M1 + M1 := by
  intro z hz
  rw [Wlo_def] at hz
  rcases Finset.mem_image₂.mp hz with ⟨r, hr, t, ht, rfl⟩
  have hr72 : r < 72 := mem_range72_iff.mp hr
  rcases Finset.mem_filter.mp ht with ⟨htS, _⟩
  rw [M1_add_M1_eq]
  have hr_mem : s1Star r ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by rw [s1Star_def]; split_ifs <;> omega, isGap_s1Star_false hr72⟩
  exact Finset.mem_image₂.mpr ⟨s1Star r, hr_mem, t, htS, rfl⟩

theorem win_pair_strict_drop {a b : ℤ} (ha : a ∈ Whi) (hb : b ∈ Wlo) :
    a - (paramB : ℤ) ∈ M1 + M1 ∧ b + (paramA : ℤ) ∈ M1 + M1 ∧
    cS1Nat (a - (paramB : ℤ)) + cS1Nat (b + (paramA : ℤ)) < cS1Nat a + cS1Nat b := by
  rw [Whi_def] at ha
  rw [Wlo_def] at hb
  rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
  rw [W303_def] at hw
  rcases Finset.mem_image₂.mp hw with ⟨r1, hr1, u, hu, rfl⟩
  have hr1_72 : r1 < 72 := mem_range72_iff.mp hr1
  rcases Finset.mem_filter.mp hu with ⟨huS, hu303⟩
  rcases Finset.mem_image₂.mp hb with ⟨r2, hr2, t, ht, rfl⟩
  have hr2_72 : r2 < 72 := mem_range72_iff.mp hr2
  rcases Finset.mem_filter.mp ht with ⟨htS, ht338⟩
  have hr1_mem : s1Star r1 ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by rw [s1Star_def]; split_ifs <;> omega, isGap_s1Star_false hr1_72⟩
  have hr2_mem : s1Star r2 ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by rw [s1Star_def]; split_ifs <;> omega, isGap_s1Star_false hr2_72⟩
  have hu197_mem : u + 197 ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩
  have hr2_35 : s1Star r2 + 35 ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by rw [s1Star_def]; split_ifs <;> omega, isGap_false_of_ge_twelve (by omega)⟩
  have ht_162 : t + 162 ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩
  have ha_sub_eq : ((paramA1 : ℤ) * s1Star r1 + (paramB1 : ℤ) * u + (paramB : ℤ)) - (paramB : ℤ) =
      (paramA1 : ℤ) * s1Star r1 + (paramB1 : ℤ) * u := by ring
  have ha_eq : (paramA1 : ℤ) * s1Star r1 + (paramB1 : ℤ) * u + (paramB : ℤ) =
      (paramA1 : ℤ) * s1Star r1 + (paramB1 : ℤ) * (u + 197 : ℕ) := by
    rw [paramB_eq]; push_cast; ring
  have hb_add_eq : ((paramA1 : ℤ) * s1Star r2 + (paramB1 : ℤ) * t) + (paramA : ℤ) =
      (paramA1 : ℤ) * (s1Star r2 + 35 : ℕ) + (paramB1 : ℤ) * (t + 162 : ℕ) := by
    rw [paramA_eq]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [ha_sub_eq, M1_add_M1_eq]; exact Finset.mem_image₂.mpr ⟨s1Star r1, hr1_mem, u, huS, rfl⟩
  · rw [hb_add_eq, M1_add_M1_eq]; exact Finset.mem_image₂.mpr ⟨s1Star r2 + 35, hr2_35, t + 162, ht_162, rfl⟩
  · rw [ha_sub_eq, ha_eq, hb_add_eq]
    have hc_a := cS1Nat_canonical_eq hr1_72 hu197_mem
    have hc_b := cS1Nat_canonical_eq hr2_72 htS
    have hc_a' := cS1Nat_le hr1_mem huS
    have hc_b' := cS1Nat_le hr2_35 ht_162
    have hdrop := dS2_cost_strict_drop
    rw [hc_a, hc_b]
    nlinarith

theorem sum_Whi_eq {βS : ℝ} :
    (∑ z ∈ Whi, Real.exp (-βS * (cS1Nat z : ℝ))) =
      Real.exp (-βS * (paramW2 : ℝ)) ^ 197 * ∑ w ∈ W303, Real.exp (-βS * (cS1Nat w : ℝ)) := by
  rw [Whi_def, Finset.sum_image (fun x _ y _ h => by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [W303_def] at hw
  rcases Finset.mem_image₂.mp hw with ⟨r, hr, u, hu, rfl⟩
  have hr72 : r < 72 := mem_range72_iff.mp hr
  rcases Finset.mem_filter.mp hu with ⟨huS, hu303⟩
  have hu197_mem : u + 197 ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    exact ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩
  have heq : (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * u + (paramB : ℤ) =
      (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * (u + 197 : ℕ) := by
    rw [paramB_eq]; push_cast; ring
  rw [heq, cS1Nat_canonical_eq hr72 hu197_mem, cS1Nat_canonical_eq hr72 huS,
      ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

private theorem bonferroni_two_term {α : Type*} [DecidableEq α] {m : ℕ}
    (U : Finset α) (E : Fin m → Finset α) (hsub : ∀ j, E j ⊆ U)
    (w : α → ℝ) (hw : ∀ x ∈ U, 0 ≤ w x) :
    (∑ j : Fin m, ∑ x ∈ E j, w x) -
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ∑ x ∈ E p.1 ∩ E p.2, w x) ≤
      ∑ x ∈ Finset.univ.biUnion E, w x := by
  have hpt : ∀ x ∈ U,
      ((Finset.univ.filter fun j : Fin m => x ∈ E j).card : ℝ) * w x -
      (((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card : ℝ) * w x ≤
      (if x ∈ Finset.univ.biUnion E then w x else 0) := by
    intro x hxU
    let S : Finset (Fin m) := Finset.univ.filter fun j => x ∈ E j
    have hpair_eq : ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card * 2 + S.card = S.card * S.card := by
      have h1 : ((Finset.univ : Finset (Fin m × Fin m)).filter
          fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2) = (S ×ˢ S).filter fun p => p.1 < p.2 := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]; tauto
      rw [h1]
      have hsym : ((S ×ˢ S).filter fun p => p.1 < p.2).card = ((S ×ˢ S).filter fun p => p.2 < p.1).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p1 _ p2 _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
      have hdiag : ((S ×ˢ S).filter fun p => p.1 = p.2).card = S.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext heq (h1.symm.trans (heq.trans h2))
        · intro j hj; exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj⟩, rfl⟩, rfl⟩
      have hpart : ((S ×ˢ S).filter fun p => p.1 < p.2) ∪
          (((S ×ˢ S).filter fun p => p.2 < p.1) ∪ ((S ×ˢ S).filter fun p => p.1 = p.2)) = S ×ˢ S := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr (Or.inr ⟨h, heq⟩)
          · exact Or.inr (Or.inl ⟨h, hgt⟩)
      have hcard_tot := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_product] at hcard_tot
      · omega
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2; exact ne_of_gt hp1.2 hp2.2
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_union] at hp1 hp2
        rcases hp2 with h2 | h2
        · exact lt_asymm hp1.2 h2.2
        · exact ne_of_lt hp1.2 h2.2
    have hmem_iff : x ∈ Finset.univ.biUnion E ↔ 0 < S.card := by
      rw [Finset.card_pos]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.Nonempty, Finset.mem_filter]
    have hcoeff_r : (S.card : ℝ) -
        (((Finset.univ : Finset (Fin m × Fin m)).filter
          fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card : ℝ) ≤
        if x ∈ Finset.univ.biUnion E then 1 else 0 := by
      have hp_nat : (((Finset.univ : Finset (Fin m × Fin m)).filter
          fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card : ℝ) * 2 + (S.card : ℝ) =
          (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hpair_eq
      by_cases hmem : x ∈ Finset.univ.biUnion E
      · simp only [hmem, ite_true]
        have hpos : 1 ≤ S.card := hmem_iff.mp hmem
        have hnat : S.card ≤ 1 + ((Finset.univ : Finset (Fin m × Fin m)).filter
            fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card := by
          rcases Nat.exists_eq_add_of_le hpos with ⟨k, hk⟩
          rw [hk] at hpair_eq
          nlinarith
        have hreal : (S.card : ℝ) ≤ 1 + (((Finset.univ : Finset (Fin m × Fin m)).filter
            fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card : ℝ) := by exact_mod_cast hnat
        linarith
      · simp only [hmem, ite_false]
        have h0 : S.card = 0 := by
          by_contra hne; exact hmem (hmem_iff.mpr (Nat.pos_of_ne_zero hne))
        have hp0 : ((Finset.univ : Finset (Fin m × Fin m)).filter
            fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card = 0 := by
          rw [h0] at hpair_eq; omega
        simp [h0, hp0]
    have hmul := mul_le_mul_of_nonneg_right hcoeff_r (hw x hxU)
    split_ifs at hmul ⊢ <;> linarith
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib] at hsum_pt
  have hRHS : ∑ x ∈ U, (if x ∈ Finset.univ.biUnion E then w x else 0) = ∑ x ∈ Finset.univ.biUnion E, w x := by
    rw [← Finset.sum_filter]
    congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hx; rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩; exact hsub j hxj
  have hLHS1 : ∑ x ∈ U, ((Finset.univ.filter fun j : Fin m => x ∈ E j).card : ℝ) * w x =
      ∑ j : Fin m, ∑ x ∈ E j, w x := by
    have h1 : ∀ x ∈ U, ((Finset.univ.filter fun j : Fin m => x ∈ E j).card : ℝ) * w x =
        ∑ j : Fin m, if x ∈ E j then w x else 0 := by
      intro x _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hsub j hx
  have hLHS2 : ∑ x ∈ U, (((Finset.univ : Finset (Fin m × Fin m)).filter
      fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card : ℝ) * w x =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ∑ x ∈ E p.1 ∩ E p.2, w x := by
    have h1 : ∀ x ∈ U, (((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => p.1 < p.2 ∧ x ∈ E p.1 ∧ x ∈ E p.2).card : ℝ) * w x =
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
          if x ∈ E p.1 ∩ E p.2 then w x else 0 := by
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine congrArg (fun T : Finset (Fin m × Fin m) => (T.card : ℝ) * w x) ?_
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter, and_iff_right_iff_imp]
    exact fun hx => hsub p.1 hx.1
  rw [hRHS, hLHS1, hLHS2] at hsum_pt
  exact hsum_pt

private theorem sum_piFinset_prod_eq {L : ℕ} (box : Fin L → Finset ℤ) (g : ℤ → ℝ) :
    (∑ y ∈ Fintype.piFinset box, ∏ i : Fin L, g (y i)) = ∏ i : Fin L, ∑ z ∈ box i, g z :=
  (Finset.prod_univ_sum box (fun _ z => g z)).symm

private theorem prod_two_slots {n : ℕ} (j0 j1 : Fin n) (hne : j0 ≠ j1) (f : Fin n → ℝ) (a b c : ℝ)
    (h0 : f j0 = a) (h1 : f j1 = b) (hrest : ∀ i, i ≠ j0 → i ≠ j1 → f i = c) :
    ∏ i : Fin n, f i = a * b * c ^ (n - 2) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j1⟩), h0, h1]
  have hr : ∏ i ∈ (Finset.univ.erase j0).erase j1, f i = c ^ (n - 2) := by
    have heach : ∀ i ∈ (Finset.univ.erase j0).erase j1, f i = c := fun i hi =>
      hrest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [Finset.prod_congr rfl heach, Finset.prod_const]
    congr 1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hr]; ring

private theorem card_lt_pairs (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2).card = m * (m - 1) / 2 := by
  have hsym : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2).card =
      ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.2 < p.1).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p1 _ p2 _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hdiag : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 = p.2).card = m := by
    refine (Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro j _; exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hpart : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2) ∪
      (((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.2 < p.1) ∪
        ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 = p.2)) = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inr heq)
    · exact Or.inr (Or.inl hgt)
  have htot := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, hsym, hdiag] at htot
  · cases m with
    | zero => simp at htot ⊢
    | succ k =>
      have h1 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      have h2 : k + 1 - 1 = k := by omega
      rw [h1] at htot
      rw [h2]
      omega
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2; exact ne_of_gt hp1.2 hp2.2
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_union] at hp1 hp2
    rcases hp2 with h2 | h2
    · exact lt_asymm hp1.2 h2.2
    · exact ne_of_lt hp1.2 h2.2

theorem ZSum_c3eAlphabet_upper_bound {βS : ℝ} (_hβ : 0 < βS) :
    let wHi := ∑ z ∈ Whi, Real.exp (-βS * (cS1Nat z : ℝ))
    let wLo := ∑ z ∈ Wlo, Real.exp (-βS * (cS1Nat z : ℝ))
    ZSum c3eAlphabet βS ≤
      (ZS1 βS) ^ paramL -
      ((paramL - 1 : ℕ) : ℝ) * (wHi * wLo * (ZS1 βS) ^ (paramL - 2)) +
      (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * (wHi ^ 2 * (ZS1 βS) ^ (paramL - 2)) := by
  classical
  intro wHi wLo
  let Yall : Finset (Fin paramL → ℤ) := Fintype.piFinset fun _ : Fin paramL => M1 + M1
  let wt : (Fin paramL → ℤ) → ℝ := fun y => ∏ i : Fin paramL, Real.exp (-βS * (cS1Nat (y i) : ℝ))
  have hwt_pos : ∀ y, 0 < wt y := fun y => Finset.prod_pos fun _ _ => Real.exp_pos _
  have hwt_eq : ∀ y, wt y = Real.exp (-βS * ((∑ i : Fin paramL, cS1Nat (y i) : ℕ) : ℝ)) := by
    intro y
    dsimp only [wt]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2; push_cast; rfl
  let Ej : Fin (paramL - 1) → Finset (Fin paramL → ℤ) := fun j =>
    Yall.filter fun y => y ⟨j.val, by omega⟩ ∈ Whi ∧ y ⟨j.val + 1, by omega⟩ ∈ Wlo
  let Eunion : Finset (Fin paramL → ℤ) := Finset.univ.biUnion Ej
  have hdom : ∀ s ∈ M2 + M2, ∃ y ∈ Yall \ Eunion,
      geomProj paramA paramB paramL y = s ∧
      Real.exp (-βS * (cS2Nat s : ℝ)) = wt y := by
    intro s hs
    rcases cS2Nat_witness hs with ⟨y, hyY, hyeq, hycost⟩
    have hnotE : y ∉ Eunion := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hyj⟩
      rcases (Finset.mem_filter.mp hyj).2 with ⟨hja, hjb⟩
      rcases win_pair_strict_drop hja hjb with ⟨ha', hb', hdrop⟩
      let j0 : Fin paramL := ⟨j.val, by omega⟩
      let j1 : Fin paramL := ⟨j.val + 1, by omega⟩
      let y' : Fin paramL → ℤ := fun i =>
        if i = j0 then y j0 - (paramB : ℤ)
        else if i = j1 then y j1 + (paramA : ℤ)
        else y i
      have hy'Y : y' ∈ Yall := by
        rw [Fintype.mem_piFinset]
        intro i
        dsimp only [y']
        split_ifs with h1 h2
        · exact ha'
        · exact hb'
        · exact Fintype.mem_piFinset.mp hyY i
      have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
      have hproj' : geomProj paramA paramB paramL y' = geomProj paramA paramB paramL y := by
        have hdiff_zero : geomProj paramA paramB paramL y' - geomProj paramA paramB paramL y = 0 := by
          rw [← geomProj_sub, geomProj_def]
          have hterm : ∀ i : Fin paramL,
              geomWeight paramA paramB paramL i.val * (y' i - y i) =
                (if i = j0 then -geomWeight paramA paramB paramL j0.val * (paramB : ℤ) else 0) +
                (if i = j1 then geomWeight paramA paramB paramL j1.val * (paramA : ℤ) else 0) := by
            intro i
            dsimp only [y']
            by_cases h1 : i = j0
            · subst h1; simp only [ite_true, hj01, ite_false]; ring
            · by_cases h2 : i = j1
              · subst h2; simp only [h1, ite_false, ite_true]; ring
              · simp only [h1, h2, ite_false]; ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          simp only [geomWeight_def, j0, j1]
          have hexp : paramL - 1 - j.val = (paramL - 1 - (j.val + 1)) + 1 := by omega
          rw [hexp, pow_succ', pow_succ']; ring
        linarith
      have hcost_lt : ∑ i : Fin paramL, cS1Nat (y' i) < ∑ i : Fin paramL, cS1Nat (y i) := by
        have hpair : ∀ f : Fin paramL → ℕ,
            ∑ i : Fin paramL, f i = f j0 + f j1 + ∑ i ∈ (Finset.univ.erase j0).erase j1, f i := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
          ring
        rw [hpair (fun i => cS1Nat (y' i)), hpair (fun i => cS1Nat (y i))]
        have hrest : ∑ i ∈ (Finset.univ.erase j0).erase j1, cS1Nat (y' i) =
            ∑ i ∈ (Finset.univ.erase j0).erase j1, cS1Nat (y i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 : i ≠ j1 := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp only [y', h2, h1, ite_false]
        have hy'0 : y' j0 = y j0 - (paramB : ℤ) := by simp only [y', ite_true]
        have hy'1 : y' j1 = y j1 + (paramA : ℤ) := by simp only [y', hj01.symm, ite_false, ite_true]
        rw [hrest, hy'0, hy'1]
        change cS1Nat (y j0 - (paramB : ℤ)) + cS1Nat (y j1 + (paramA : ℤ)) <
          cS1Nat (y j0) + cS1Nat (y j1) at hdrop
        omega
      have hle' := cS2Nat_le hy'Y
      rw [hproj', hyeq, ← hycost] at hle'
      omega
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hnotE⟩, hyeq, by rw [hwt_eq, hycost]⟩
  have hZ_le_sdiff : ZSum c3eAlphabet βS ≤ (∑ y ∈ Yall, wt y) - (∑ y ∈ Eunion, wt y) := by
    choose yOf hyMem hyProj hyWt using fun (s : ℤ) (hs : s ∈ M2 + M2) => hdom s hs
    let f : ℤ → (Fin paramL → ℤ) := fun s => if h : s ∈ M2 + M2 then yOf s h else fun _ => 0
    have hinj : Set.InjOn f ((M2 + M2 : Finset ℤ) : Set ℤ) := by
      intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_coe.mp hs1
      have h2 := Finset.mem_coe.mp hs2
      simp only [f, h1, h2, dite_true] at heq
      rw [← hyProj s1 h1, ← hyProj s2 h2, heq]
    have hE_sub : Eunion ⊆ Yall := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨j, _, hyj⟩
      exact (Finset.mem_filter.mp hyj).1
    have hsdiff_sum : (∑ y ∈ Yall \ Eunion, wt y) = (∑ y ∈ Yall, wt y) - (∑ y ∈ Eunion, wt y) := by
      have := Finset.sum_sdiff hE_sub (f := wt)
      linarith
    rw [← hsdiff_sum, ZSum_def, c3eAlphabet_M_def, c3eAlphabet_cS_def]
    calc ∑ s ∈ M2 + M2, Real.exp (-βS * (cS2Nat s : ℝ))
        = ∑ s ∈ M2 + M2, wt (f s) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          simp only [f, hs, dite_true]; exact hyWt s hs
      _ = ∑ y ∈ (M2 + M2).image f, wt y := (Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ y ∈ Yall \ Eunion, wt y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => (hwt_pos y).le)
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
          simp only [f, hs, dite_true]; exact hyMem s hs
  have hYall_sum : ∑ y ∈ Yall, wt y = (ZS1 βS) ^ paramL := by
    rw [show ∑ y ∈ Yall, wt y = ∏ _i : Fin paramL, ∑ z ∈ M1 + M1, Real.exp (-βS * (cS1Nat z : ℝ)) from
      sum_piFinset_prod_eq (fun _ : Fin paramL => M1 + M1) (fun z => Real.exp (-βS * (cS1Nat z : ℝ)))]
    simp only [ZS1_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbonf := bonferroni_two_term Yall Ej (fun j y hy => (Finset.mem_filter.mp hy).1)
    wt (fun y _ => (hwt_pos y).le)
  have hEj_sum : ∀ j : Fin (paramL - 1), ∑ y ∈ Ej j, wt y = wHi * wLo * (ZS1 βS) ^ (paramL - 2) := by
    intro j
    let j0 : Fin paramL := ⟨j.val, by omega⟩
    let j1 : Fin paramL := ⟨j.val + 1, by omega⟩
    have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
    let setAt : Fin paramL → Finset ℤ := fun i =>
      if i = j0 then Whi else if i = j1 then Wlo else M1 + M1
    have hEj_eq : Ej j = Fintype.piFinset setAt := by
      ext y
      simp only [Ej, Yall, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hy, h0, h1⟩ i
        dsimp only [setAt]
        split_ifs with hi0 hi1
        · subst hi0; exact h0
        · subst hi1; exact h1
        · exact hy i
      · intro hy
        refine ⟨fun i => ?_, ?_, ?_⟩
        · have hi := hy i; dsimp only [setAt] at hi
          split_ifs at hi
          · exact Whi_subset hi
          · exact Wlo_subset hi
          · exact hi
        · have h0 := hy j0; simp only [setAt, ite_true] at h0; exact h0
        · have h1 := hy j1; simp only [setAt, hj01.symm, ite_false, ite_true] at h1; exact h1
    rw [hEj_eq, sum_piFinset_prod_eq setAt (fun z => Real.exp (-βS * (cS1Nat z : ℝ)))]
    exact prod_two_slots j0 j1 hj01 (fun i => ∑ z ∈ setAt i, Real.exp (-βS * (cS1Nat z : ℝ)))
      wHi wLo (ZS1 βS)
      (by simp only [setAt, ite_true, wHi])
      (by simp only [setAt, hj01.symm, ite_false, ite_true, wLo])
      (fun i hi0 hi1 => by simp only [setAt, hi0, hi1, ite_false, ZS1_def])
  have hEjk_le : ∀ j k : Fin (paramL - 1), j < k →
      ∑ y ∈ Ej j ∩ Ej k, wt y ≤ wHi ^ 2 * (ZS1 βS) ^ (paramL - 2) := by
    intro j k hjk
    let j0 : Fin paramL := ⟨j.val, by omega⟩
    let k0 : Fin paramL := ⟨k.val, by omega⟩
    have hjk0 : j0 ≠ k0 := by intro h; have := congrArg Fin.val h; dsimp only [j0, k0] at this; exact (ne_of_lt hjk) (Fin.ext this)
    let box : Fin paramL → Finset ℤ := fun i => if i = j0 ∨ i = k0 then Whi else M1 + M1
    have hsub : Ej j ∩ Ej k ⊆ Fintype.piFinset box := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyj, hyk⟩
      rcases Finset.mem_filter.mp hyj with ⟨hyY, hj0, _⟩
      rcases Finset.mem_filter.mp hyk with ⟨_, hk0, _⟩
      rw [Fintype.mem_piFinset]
      intro i
      dsimp only [box]
      split_ifs with h
      · rcases h with rfl | rfl <;> assumption
      · exact Fintype.mem_piFinset.mp hyY i
    calc ∑ y ∈ Ej j ∩ Ej k, wt y
        ≤ ∑ y ∈ Fintype.piFinset box, wt y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => (hwt_pos y).le
      _ = ∏ i : Fin paramL, ∑ z ∈ box i, Real.exp (-βS * (cS1Nat z : ℝ)) :=
          sum_piFinset_prod_eq box (fun z => Real.exp (-βS * (cS1Nat z : ℝ)))
      _ = wHi ^ 2 * (ZS1 βS) ^ (paramL - 2) := by
          have hp := prod_two_slots j0 k0 hjk0 (fun i => ∑ z ∈ box i, Real.exp (-βS * (cS1Nat z : ℝ)))
            wHi wHi (ZS1 βS)
            (by simp only [box, true_or, ite_true, wHi])
            (by simp only [box, or_true, ite_true, wHi])
            (fun i hi0 hi1 => by simp only [box, hi0, hi1]; simp only [or_self, ite_false, ZS1_def])
          rw [hp]; ring
  have hpairs_card : ((Finset.univ : Finset (Fin (paramL - 1) × Fin (paramL - 1))).filter
      fun p => p.1 < p.2).card = (paramL - 1) * (paramL - 2) / 2 := by
    have h := card_lt_pairs (paramL - 1)
    have hsub : paramL - 1 - 1 = paramL - 2 := by omega
    rwa [hsub] at h
  have hsum1 : ∑ j : Fin (paramL - 1), ∑ y ∈ Ej j, wt y =
      ((paramL - 1 : ℕ) : ℝ) * (wHi * wLo * (ZS1 βS) ^ (paramL - 2)) := by
    simp only [hEj_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ p ∈ (Finset.univ : Finset (Fin (paramL - 1) × Fin (paramL - 1))).filter (fun p => p.1 < p.2),
      ∑ y ∈ Ej p.1 ∩ Ej p.2, wt y ≤
      (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * (wHi ^ 2 * (ZS1 βS) ^ (paramL - 2)) := by
    calc _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (paramL - 1) × Fin (paramL - 1))).filter (fun p => p.1 < p.2),
          (wHi ^ 2 * (ZS1 βS) ^ (paramL - 2)) :=
          Finset.sum_le_sum fun p hp => hEjk_le p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * (wHi ^ 2 * (ZS1 βS) ^ (paramL - 2)) := by
          rw [Finset.sum_const, hpairs_card, nsmul_eq_mul]
  linarith

private theorem sum_canonical_trunc_eq {βS : ℝ} (hβ : 0 < βS) (K : ℕ) (hK12 : 12 ≤ K) (hKU : K ≤ 2 * paramU) :
    let y1 := Real.exp (-βS * (paramW1 : ℝ))
    let y2 := Real.exp (-βS * (paramW2 : ℝ))
    (∑ z ∈ Finset.image₂ (fun (r u : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * u)
        range72 (S0Sum.filter fun u => u ≤ K),
      Real.exp (-βS * (cS1Nat z : ℝ))) =
      (∑ r ∈ range72, y1 ^ s1Star r) *
        ((1 - y2 ^ (K + 1)) / (1 - y2) - (y2 ^ 1 + y2 ^ 2 + y2 ^ 3 + y2 ^ 6 + y2 ^ 7 + y2 ^ 11)) := by
  intro y1 y2
  have hy2_lt1 : y2 < 1 := by
    dsimp only [y2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith
  let Qset : Finset ℕ := (Finset.range (K + 1)).filter fun u => isGap u = false
  have hQeq : (S0Sum.filter fun u => u ≤ K) = Qset := by
    ext u
    simp only [Finset.mem_filter, mem_S0Sum_iff, Qset, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hg⟩, huK⟩; exact ⟨by omega, hg⟩
    · rintro ⟨huK, hg⟩; exact ⟨⟨by omega, hg⟩, by omega⟩
  rw [hQeq]
  let f : ℕ × ℕ → ℤ := fun p => (paramA1 : ℤ) * s1Star p.1 + (paramB1 : ℤ) * p.2
  have himg : Finset.image₂ (fun (r u : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * u)
      range72 Qset = (range72 ×ˢ Qset).image f := by
    ext z; simp only [Finset.mem_image₂, Finset.mem_image, Finset.mem_product, Prod.exists, f]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  have hinj : Set.InjOn f ((range72 ×ˢ Qset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := mem_range72_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp1)).1
    have h2 := mem_range72_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp2)).1
    have hnat : paramA1 * s1Star p1.1 + paramB1 * p1.2 = paramA1 * s1Star p2.1 + paramB1 * p2.2 := by
      dsimp only [f] at heq; omega
    rcases s1_canonical_unique h1 h2 hnat with ⟨hr, hq⟩
    exact Prod.ext hr hq
  rw [himg, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  have hterm : ∑ p ∈ range72 ×ˢ Qset, Real.exp (-βS * (cS1Nat (f p) : ℝ)) =
      ∑ p ∈ range72 ×ˢ Qset, y1 ^ s1Star p.1 * y2 ^ p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hr72 : p.1 < 72 := mem_range72_iff.mp (Finset.mem_product.mp hp).1
    have huQ := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
    have huS : p.2 ∈ S0Sum := by
      rw [mem_S0Sum_iff]; exact ⟨by have := Finset.mem_range.mp huQ.1; omega, huQ.2⟩
    dsimp only [f]
    rw [cS1Nat_canonical_eq hr72 huS]
    dsimp only [y1, y2]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hterm, Finset.sum_product]
  have hfact : (∑ r ∈ range72, ∑ q ∈ Qset, y1 ^ s1Star r * y2 ^ q) =
      (∑ r ∈ range72, y1 ^ s1Star r) * (∑ q ∈ Qset, y2 ^ q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum Qset (fun q => y2 ^ q) (y1 ^ s1Star r)).symm
  rw [hfact, sum_nonGap_pow_eq (ne_of_lt hy2_lt1) (by omega : 12 ≤ K + 1)]

private theorem sum_canonical_trunc_ge_ratio {βS : ℝ} (hβ : 0 < βS) (K : ℕ) (hK12 : 12 ≤ K) (hKU : K ≤ 2 * paramU) :
    let y2 := Real.exp (-βS * (paramW2 : ℝ))
    (1 - y2 ^ (K + 1) / (1 - y2)) * ZS1 βS ≤
      ∑ z ∈ Finset.image₂ (fun (r u : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * u)
        range72 (S0Sum.filter fun u => u ≤ K),
      Real.exp (-βS * (cS1Nat z : ℝ)) := by
  intro y2
  by_cases hneg : 1 - y2 ^ (K + 1) / (1 - y2) ≤ 0
  · have h1 : (1 - y2 ^ (K + 1) / (1 - y2)) * ZS1 βS ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (ZS1_pos βS).le
    have h2 : 0 ≤ ∑ z ∈ Finset.image₂ (fun (r u : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * u)
        range72 (S0Sum.filter fun u => u ≤ K), Real.exp (-βS * (cS1Nat z : ℝ)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    linarith only [h1, h2]
  · push Not at hneg
    rw [sum_canonical_trunc_eq hβ K hK12 hKU]
    let y1 := Real.exp (-βS * (paramW1 : ℝ))
    let Sr : ℝ := ∑ r ∈ range72, y1 ^ s1Star r
    let G : ℝ := y2 ^ 1 + y2 ^ 2 + y2 ^ 3 + y2 ^ 6 + y2 ^ 7 + y2 ^ 11
    let H : ℝ := 1 / (1 - y2) - G
    have hy2_pos : 0 < y2 := Real.exp_pos _
    have hy2_lt1 : y2 < 1 := by
      dsimp only [y2]; rw [Real.exp_lt_one_iff]
      have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
      nlinarith
    have h1my : 0 < 1 - y2 := by linarith
    have h0mem : 0 ∈ (Finset.range (K + 1)).filter (fun q => isGap q = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [isGap_def]; decide⟩
    have hge1 : 1 ≤ (1 - y2 ^ (K + 1)) / (1 - y2) - G := by
      rw [← sum_nonGap_pow_eq (ne_of_lt hy2_lt1) (by omega : 12 ≤ K + 1)]
      have h1 := Finset.single_le_sum (f := fun q => y2 ^ q) (fun q _ => pow_nonneg hy2_pos.le q) h0mem
      simpa using h1
    have hdiff_eq : (1 - y2 ^ (K + 1)) / (1 - y2) - G = H - y2 ^ (K + 1) / (1 - y2) := by
      dsimp only [H]; ring
    have hH_ge1 : 1 ≤ H := by
      have htail_nn : 0 ≤ y2 ^ (K + 1) / (1 - y2) := div_nonneg (pow_nonneg hy2_pos.le _) h1my.le
      linarith only [hge1, hdiff_eq, htail_nn]
    have hH_pos : 0 < H := by linarith only [hH_ge1]
    have hZS_le : ZS1 βS ≤ Sr * H := ZS1_upper_bound hβ
    have hrat : 1 - y2 ^ (K + 1) / (1 - y2) ≤ (H - y2 ^ (K + 1) / (1 - y2)) / H := by
      rw [le_div_iff₀ hH_pos]
      have htail_nn : 0 ≤ y2 ^ (K + 1) / (1 - y2) := div_nonneg (pow_nonneg hy2_pos.le _) h1my.le
      nlinarith only [hH_ge1, htail_nn]
    have hSr_nn : 0 ≤ Sr := Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
    calc (1 - y2 ^ (K + 1) / (1 - y2)) * ZS1 βS
        ≤ (1 - y2 ^ (K + 1) / (1 - y2)) * (Sr * H) :=
          mul_le_mul_of_nonneg_left hZS_le hneg.le
      _ ≤ ((H - y2 ^ (K + 1) / (1 - y2)) / H) * (Sr * H) :=
          mul_le_mul_of_nonneg_right hrat (mul_nonneg hSr_nn hH_pos.le)
      _ = Sr * (H - y2 ^ (K + 1) / (1 - y2)) := by field_simp [hH_pos.ne']
      _ = Sr * ((1 - y2 ^ (K + 1)) / (1 - y2) - G) := by rw [← hdiff_eq]

theorem ZSum_c3eAlphabet_factor_bound {βS : ℝ} (hβ : 0 < βS)
    (htail : Real.exp (-βS * (paramW2 : ℝ)) ^ 304 ≤ 1 - Real.exp (-βS * (paramW2 : ℝ))) :
    let y2 := Real.exp (-βS * (paramW2 : ℝ))
    ZSum c3eAlphabet βS ≤ (ZS1 βS) ^ paramL *
      (1 - ((paramL - 1 : ℕ) : ℝ) * (y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2))) +
        (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * y2 ^ 394) := by
  intro y2
  have hy2_pos : 0 < y2 := Real.exp_pos _
  have hy2_lt1 : y2 < 1 := by
    dsimp only [y2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith
  have h1my : 0 < 1 - y2 := by linarith
  have h304_nn : 0 ≤ 1 - y2 ^ 304 / (1 - y2) := by
    have : y2 ^ 304 / (1 - y2) ≤ 1 := (div_le_one h1my).mpr htail
    linarith only [this]
  have h339_le : y2 ^ 339 ≤ y2 ^ 304 := pow_le_pow_of_le_one hy2_pos.le hy2_lt1.le (by omega)
  have h339_nn : 0 ≤ 1 - y2 ^ 339 / (1 - y2) := by
    have : y2 ^ 339 / (1 - y2) ≤ 1 := (div_le_one h1my).mpr (h339_le.trans htail)
    linarith only [this]
  have hZS_pos : 0 < ZS1 βS := ZS1_pos βS
  let wHi : ℝ := ∑ z ∈ Whi, Real.exp (-βS * (cS1Nat z : ℝ))
  let wLo : ℝ := ∑ z ∈ Wlo, Real.exp (-βS * (cS1Nat z : ℝ))
  have hw303_ge : (1 - y2 ^ 304 / (1 - y2)) * ZS1 βS ≤ ∑ w ∈ W303, Real.exp (-βS * (cS1Nat w : ℝ)) := by
    rw [W303_def]; exact sum_canonical_trunc_ge_ratio hβ 303 (by omega) (by rw [paramU_def]; omega)
  have hwLo_ge : (1 - y2 ^ 339 / (1 - y2)) * ZS1 βS ≤ wLo := by
    dsimp only [wLo]; rw [Wlo_def]; exact sum_canonical_trunc_ge_ratio hβ 338 (by omega) (by rw [paramU_def]; omega)
  have hwHi_ge : y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * ZS1 βS ≤ wHi := by
    dsimp only [wHi]; rw [sum_Whi_eq]
    have hmul := mul_le_mul_of_nonneg_left hw303_ge (pow_nonneg hy2_pos.le 197)
    linarith only [hmul]
  have hwHi_le : wHi ≤ y2 ^ 197 * ZS1 βS := by
    dsimp only [wHi]; rw [sum_Whi_eq]
    have hsub : W303 ⊆ M1 + M1 := by
      intro w hw
      rw [W303_def] at hw
      rcases Finset.mem_image₂.mp hw with ⟨r, hr, u, hu, rfl⟩
      have hr72 : r < 72 := mem_range72_iff.mp hr
      rcases Finset.mem_filter.mp hu with ⟨huS, _⟩
      rw [M1_add_M1_eq]
      refine Finset.mem_image₂.mpr ⟨s1Star r, ?_, u, huS, rfl⟩
      rw [mem_S0Sum_iff, paramU_def]
      exact ⟨by rw [s1Star_def]; split_ifs <;> omega, isGap_s1Star_false hr72⟩
    have hle : ∑ w ∈ W303, Real.exp (-βS * (cS1Nat w : ℝ)) ≤ ZS1 βS := by
      rw [ZS1_def]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hy2_pos.le 197)
  have hwHi_nn : 0 ≤ wHi := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hprod_ge : y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2)) * (ZS1 βS) ^ 2 ≤ wHi * wLo := by
    have h1 := mul_le_mul hwHi_ge hwLo_ge
      (mul_nonneg h339_nn hZS_pos.le) hwHi_nn
    nlinarith only [h1]
  have hsq_le : wHi ^ 2 ≤ y2 ^ 394 * (ZS1 βS) ^ 2 := by
    have h1 : wHi ^ 2 ≤ (y2 ^ 197 * ZS1 βS) ^ 2 := by nlinarith only [hwHi_nn, hwHi_le]
    have h2 : (y2 ^ 197 * ZS1 βS) ^ 2 = y2 ^ 394 * (ZS1 βS) ^ 2 := by ring
    linarith only [h1, h2]
  have hbase := ZSum_c3eAlphabet_upper_bound hβ
  have hpow_eq : (ZS1 βS) ^ paramL = (ZS1 βS) ^ 2 * (ZS1 βS) ^ (paramL - 2) := by
    rw [← pow_add]; congr 1; rw [paramL_def]
  have hpow_nn : 0 ≤ (ZS1 βS) ^ (paramL - 2) := pow_nonneg hZS_pos.le _
  have hc1_nn : (0 : ℝ) ≤ ((paramL - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc2_nn : (0 : ℝ) ≤ (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht1 : ((paramL - 1 : ℕ) : ℝ) * (y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2)) *
      (ZS1 βS) ^ 2) * (ZS1 βS) ^ (paramL - 2) ≤
      ((paramL - 1 : ℕ) : ℝ) * (wHi * wLo * (ZS1 βS) ^ (paramL - 2)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_ge hpow_nn) hc1_nn
    linarith only [this]
  have ht2 : (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * (wHi ^ 2 * (ZS1 βS) ^ (paramL - 2)) ≤
      (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * (y2 ^ 394 * (ZS1 βS) ^ 2 * (ZS1 βS) ^ (paramL - 2)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le hpow_nn) hc2_nn
    linarith only [this]
  have hrew : (ZS1 βS) ^ paramL *
      (1 - ((paramL - 1 : ℕ) : ℝ) * (y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2))) +
        (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * y2 ^ 394) =
      (ZS1 βS) ^ paramL -
        ((paramL - 1 : ℕ) : ℝ) * (y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2)) *
          (ZS1 βS) ^ 2) * (ZS1 βS) ^ (paramL - 2) +
        (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * (y2 ^ 394 * (ZS1 βS) ^ 2 * (ZS1 βS) ^ (paramL - 2)) := by
    rw [hpow_eq]; ring
  rw [hrew]
  linarith only [hbase, ht1, ht2]


private theorem max_ge_sum_sub_half_pairwise_min {α : Type*} [DecidableEq α]
    (F : Finset α) (hF : F.Nonempty) (w : α → ℝ) (hw : ∀ x ∈ F, 0 ≤ w x) :
    ∃ xstar ∈ F, (∑ x ∈ F, w x) -
      (1 / 2 : ℝ) * (∑ p ∈ (F ×ˢ F).filter (fun p => p.1 ≠ p.2), min (w p.1) (w p.2)) ≤ w xstar := by
  obtain ⟨xstar, hxm, hxmax⟩ := Finset.exists_max_image F w hF
  refine ⟨xstar, hxm, ?_⟩
  let S1 : Finset (α × α) := (F.erase xstar).image fun y => (xstar, y)
  let S2 : Finset (α × α) := (F.erase xstar).image fun y => (y, xstar)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨y1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨y2, hy2, heq⟩
    have hfst : y2 = xstar := congrArg Prod.fst heq
    exact (Finset.mem_erase.mp hy2).1 hfst
  have hsub : S1 ∪ S2 ⊆ (F ×ˢ F).filter fun p => p.1 ≠ p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨y, hy, rfl⟩
      rcases Finset.mem_erase.mp hy with ⟨hne, hyF⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxm, hyF⟩, hne.symm⟩
    · rcases Finset.mem_image.mp hp2 with ⟨y, hy, rfl⟩
      rcases Finset.mem_erase.mp hy with ⟨hne, hyF⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyF, hxm⟩, hne⟩
  have hS1 : ∑ p ∈ S1, min (w p.1) (w p.2) = ∑ y ∈ F.erase xstar, w y := by
    rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    refine Finset.sum_congr rfl fun y hy => min_eq_right (hxmax y (Finset.mem_erase.mp hy).2)
  have hS2 : ∑ p ∈ S2, min (w p.1) (w p.2) = ∑ y ∈ F.erase xstar, w y := by
    rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    refine Finset.sum_congr rfl fun y hy => min_eq_left (hxmax y (Finset.mem_erase.mp hy).2)
  have hge : 2 * ∑ y ∈ F.erase xstar, w y ≤
      ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 ≠ p.2), min (w p.1) (w p.2) := by
    calc 2 * ∑ y ∈ F.erase xstar, w y
        = (∑ p ∈ S1, min (w p.1) (w p.2)) + (∑ p ∈ S2, min (w p.1) (w p.2)) := by rw [hS1, hS2]; ring
      _ = ∑ p ∈ S1 ∪ S2, min (w p.1) (w p.2) := (Finset.sum_union hdisj).symm
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 ≠ p.2), min (w p.1) (w p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
          exact le_min (hw p.1 h1) (hw p.2 h2)
  have hsplit : ∑ x ∈ F, w x = w xstar + ∑ y ∈ F.erase xstar, w y :=
    (Finset.add_sum_erase F w hxm).symm
  linarith

theorem ZDiff_c3eAlphabet_ge_pairwise_min {βD : ℝ} (hβ : 0 ≤ βD) :
    let Dall := Fintype.piFinset fun _ : Fin paramL => M1 - M1
    let wD : (Fin paramL → ℤ) → ℝ := fun z => ∏ i : Fin paramL, Real.exp (-βD * (cD1Nat (z i) : ℝ))
    (ZD1 βD) ^ paramL -
      (1 / 2 : ℝ) * (∑ p ∈ (Dall ×ˢ Dall).filter (fun p => p.1 ≠ p.2 ∧
          geomProj paramA paramB paramL p.1 = geomProj paramA paramB paramL p.2),
        min (wD p.1) (wD p.2)) ≤ ZDiff c3eAlphabet βD := by
  classical
  intro Dall wD
  let proj : (Fin paramL → ℤ) → ℤ := geomProj paramA paramB paramL
  let fiber : ℤ → Finset (Fin paramL → ℤ) := fun d => Dall.filter fun z => proj z = d
  have hmaps : ∀ z ∈ Dall, proj z ∈ M2 - M2 := fun z hz => (cD2Nat_le_sum_cD1Nat hz).1
  have hZD_tot : (ZD1 βD) ^ paramL = ∑ d ∈ M2 - M2, ∑ z ∈ fiber d, wD z := by
    have h1 : (ZD1 βD) ^ paramL = ∑ z ∈ Dall, wD z := by
      rw [show ∑ z ∈ Dall, wD z = ∏ _i : Fin paramL, ∑ d ∈ M1 - M1, Real.exp (-βD * (cD1Nat d : ℝ)) from
        sum_piFinset_prod_eq (fun _ : Fin paramL => M1 - M1) (fun d => Real.exp (-βD * (cD1Nat d : ℝ)))]
      simp [ZD1_def, Finset.prod_const]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcoll_tot : ∑ p ∈ (Dall ×ˢ Dall).filter (fun p => p.1 ≠ p.2 ∧ proj p.1 = proj p.2),
        min (wD p.1) (wD p.2) =
      ∑ d ∈ M2 - M2, ∑ p ∈ (fiber d ×ˢ fiber d).filter (fun p => p.1 ≠ p.2), min (wD p.1) (wD p.2) := by
    have hmaps2 : ∀ p ∈ (Dall ×ˢ Dall).filter (fun p => p.1 ≠ p.2 ∧ proj p.1 = proj p.2), proj p.1 ∈ M2 - M2 :=
      fun p hp => hmaps p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_product, fiber]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hne, hp12⟩, hp1d⟩
      exact ⟨⟨⟨h1, hp1d⟩, ⟨h2, hp12.symm.trans hp1d⟩⟩, hne⟩
    · rintro ⟨⟨⟨h1, hp1d⟩, ⟨h2, hp2d⟩⟩, hne⟩
      exact ⟨⟨⟨h1, h2⟩, hne, hp1d.trans hp2d.symm⟩, hp1d⟩
  rw [hZD_tot, hcoll_tot, Finset.mul_sum, ← Finset.sum_sub_distrib, ZDiff_def,
      c3eAlphabet_M_def, c3eAlphabet_cD_def]
  refine Finset.sum_le_sum fun d hd => ?_
  by_cases hne : (fiber d).Nonempty
  · obtain ⟨zstar, hzstar, hbound⟩ :=
      max_ge_sum_sub_half_pairwise_min (fiber d) hne wD (fun z _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    refine hbound.trans ?_
    have hzD : zstar ∈ Dall := (Finset.mem_filter.mp hzstar).1
    have hzP : geomProj paramA paramB paramL zstar = d := (Finset.mem_filter.mp hzstar).2
    have hle := (cD2Nat_le_sum_cD1Nat hzD).2
    rw [hzP] at hle
    dsimp only [wD]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have hle_r : (cD2Nat d : ℝ) ≤ ∑ i : Fin paramL, (cD1Nat (zstar i) : ℝ) := by exact_mod_cast hle
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.sum_empty, Finset.empty_product, Finset.filter_empty, mul_zero, sub_zero]
    exact (Real.exp_pos _).le

end C3eDual

end
