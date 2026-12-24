module

public import C3eDual.FreimanLattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import C3eDual.C3aTransfer

public section

namespace C3eDual

open scoped Pointwise BigOperators

structure CostAlphabet where
  M : Finset ℤ
  B : ℤ
  hB : 0 ≤ B
  hM_mem : ∀ a ∈ M, 0 ≤ a ∧ a ≤ B
  h0_mem : (0 : ℤ) ∈ M
  cM : ℤ → ℝ
  cM_nonneg : ∀ a ∈ M, 0 ≤ cM a
  cM_zero : cM 0 = 0
  cS : ℤ → ℝ
  cS_le : ∀ a ∈ M, ∀ b ∈ M, cS (a + b) ≤ cM a + cM b
  cD : ℤ → ℝ
  cD_nonneg : ∀ d ∈ M - M, 0 ≤ cD d
  cD_witness : ∀ d ∈ M - M, ∃ a ∈ M, ∃ b ∈ M, a - b = d ∧ cM a + cM b = cD d

noncomputable def ZSum (A : CostAlphabet) (βS : ℝ) : ℝ :=
  ∑ s ∈ A.M + A.M, Real.exp (-βS * A.cS s)

theorem ZSum_def (A : CostAlphabet) (βS : ℝ) :
    ZSum A βS = ∑ s ∈ A.M + A.M, Real.exp (-βS * A.cS s) := by rfl

noncomputable def ZDiff (A : CostAlphabet) (βD : ℝ) : ℝ :=
  ∑ d ∈ A.M - A.M, Real.exp (-βD * A.cD d)

theorem ZDiff_def (A : CostAlphabet) (βD : ℝ) :
    ZDiff A βD = ∑ d ∈ A.M - A.M, Real.exp (-βD * A.cD d) := by rfl

theorem ZSum_pos (A : CostAlphabet) (βS : ℝ) : 0 < ZSum A βS := by
  rw [ZSum_def]
  refine Finset.sum_pos (fun s _ => Real.exp_pos _) ?_
  exact ⟨0 + 0, Finset.add_mem_add A.h0_mem A.h0_mem⟩

theorem ZDiff_pos (A : CostAlphabet) (βD : ℝ) : 0 < ZDiff A βD := by
  rw [ZDiff_def]
  refine Finset.sum_pos (fun d _ => Real.exp_pos _) ?_
  exact ⟨0 - 0, Finset.sub_mem_sub A.h0_mem A.h0_mem⟩

noncomputable def costShell (A : CostAlphabet) (N : ℕ) (Lbud : ℝ) : Finset (Fin N → ℤ) :=
  (Fintype.piFinset fun _ : Fin N => A.M).filter (fun x => ∑ j : Fin N, A.cM (x j) ≤ Lbud)

theorem costShell_def (A : CostAlphabet) (N : ℕ) (Lbud : ℝ) :
    costShell A N Lbud =
      (Fintype.piFinset fun _ : Fin N => A.M).filter (fun x => ∑ j : Fin N, A.cM (x j) ≤ Lbud) := by
  rfl

theorem card_costShell_add_chernoff (A : CostAlphabet) (N : ℕ) (Lbud βS : ℝ) (hβS : 0 ≤ βS) :
    ((costShell A N Lbud + costShell A N Lbud).card : ℝ) * Real.exp (-2 * βS * Lbud) ≤
      (ZSum A βS) ^ N := by
  have hsub : costShell A N Lbud + costShell A N Lbud ⊆
      Fintype.piFinset (fun _ : Fin N => A.M + A.M) := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [costShell_def] at hx hy
    have hxM := (Finset.mem_filter.mp hx).1
    have hyM := (Finset.mem_filter.mp hy).1
    rw [Fintype.mem_piFinset] at hxM hyM ⊢
    intro j
    exact Finset.add_mem_add (hxM j) (hyM j)
  have hterm : ∀ z ∈ costShell A N Lbud + costShell A N Lbud,
      Real.exp (-2 * βS * Lbud) ≤ ∏ j : Fin N, Real.exp (-βS * A.cS (z j)) := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [costShell_def] at hx hy
    have hxF := Finset.mem_filter.mp hx
    have hyF := Finset.mem_filter.mp hy
    have hxM := Fintype.mem_piFinset.mp hxF.1
    have hyM := Fintype.mem_piFinset.mp hyF.1
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum_le : ∑ j : Fin N, A.cS (x j + y j) ≤ ∑ j : Fin N, (A.cM (x j) + A.cM (y j)) :=
      Finset.sum_le_sum fun j _ => A.cS_le (x j) (hxM j) (y j) (hyM j)
    rw [Finset.sum_add_distrib] at hsum_le
    have h2L : ∑ j : Fin N, A.cS (x j + y j) ≤ 2 * Lbud := by linarith [hxF.2, hyF.2]
    have hmul : ∑ j : Fin N, (-βS * A.cS (x j + y j)) = -βS * ∑ j : Fin N, A.cS (x j + y j) := by
      rw [← Finset.mul_sum]
    simp only [Pi.add_apply]
    rw [hmul]
    nlinarith
  calc
    ((costShell A N Lbud + costShell A N Lbud).card : ℝ) * Real.exp (-2 * βS * Lbud)
        = ∑ _z ∈ costShell A N Lbud + costShell A N Lbud, Real.exp (-2 * βS * Lbud) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ costShell A N Lbud + costShell A N Lbud, ∏ j : Fin N, Real.exp (-βS * A.cS (z j)) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : Fin N => A.M + A.M),
          ∏ j : Fin N, Real.exp (-βS * A.cS (z j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    _ = ∏ _j : Fin N, ∑ s ∈ A.M + A.M, Real.exp (-βS * A.cS s) :=
          (Finset.prod_univ_sum (fun _ : Fin N => A.M + A.M) (fun (_ : Fin N) s => Real.exp (-βS * A.cS s))).symm
    _ = (ZSum A βS) ^ N := by
          simp [ZSum_def, Finset.prod_const]

private theorem exists_pow_lt_exp_pow (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ((N + 1 : ℕ) : ℝ) ^ k < r ^ N := by
  have htend := tendsto_pow_const_div_const_pow_of_one_lt k hr
  have hrpos : 0 < r := by linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) ^ k / r ^ n) < 1 / r := by
    have hball := htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / r by positivity))
    filter_upwards [hball] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans_lt hn
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  have hlt := hM (M + 1) (Nat.le_succ M)
  have hrp : 0 < r ^ (M + 1) := pow_pos hrpos (M + 1)
  rw [div_lt_div_iff₀ hrp hrpos, one_mul, pow_succ] at hlt
  have : ((M + 1 : ℕ) : ℝ) ^ k * r < r ^ M * r := by
    push_cast at hlt ⊢; linarith
  exact lt_of_mul_lt_mul_right this hrpos.le

theorem exists_finset_diff_gt_sum_rpow (A : CostAlphabet) {R βS : ℝ}
    (hR : 0 < R) (hβS : 0 ≤ βS)
    (hgap : (ZSum A βS) ^ R < ZDiff A (R * βS)) :
    ∃ S : Finset ℤ, S.Nonempty ∧ ((S + S).card : ℝ) ^ R < ((S - S).card : ℝ) := by
  classical
  let D : Finset ℤ := A.M - A.M
  have hZS_pos : 0 < ZSum A βS := ZSum_pos A βS
  have hZD_pos : 0 < ZDiff A (R * βS) := ZDiff_pos A (R * βS)
  have hbase_pos : 0 < (ZSum A βS) ^ R := Real.rpow_pos_of_pos hZS_pos R
  let ratio : ℝ := ZDiff A (R * βS) / (ZSum A βS) ^ R
  have hratio_gt : 1 < ratio := by
    dsimp only [ratio]
    rw [one_lt_div hbase_pos]
    exact hgap
  have hratio2_gt : 1 < ratio ^ 2 := by nlinarith
  obtain ⟨N, hN_lt⟩ := exists_pow_lt_exp_pow (2 * D.card) hratio2_gt
  let βD : ℝ := R * βS
  let WN : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N => D
  let Tall : Finset (D → ℕ) := Fintype.piFinset fun _ : D => Finset.range (N + 1)
  let typeOf : (Fin N → ℤ) → (D → ℕ) :=
    fun z d => (Finset.univ.filter fun j : Fin N => z j = d.val).card
  let fiber : (D → ℕ) → Finset (Fin N → ℤ) := fun t => WN.filter fun z => typeOf z = t
  let Lcost : (D → ℕ) → ℝ := fun t => ∑ d : D, (t d : ℝ) * A.cD d.val
  have hsum_by_type : ∀ (f : ℤ → ℝ) (z : Fin N → ℤ), z ∈ WN →
      ∑ j : Fin N, f (z j) = ∑ d : D, ((typeOf z d : ℕ) : ℝ) * f d.val := by
    intro f z hz
    have hmap : ∀ j ∈ (Finset.univ : Finset (Fin N)), (⟨z j, Fintype.mem_piFinset.mp hz j⟩ : D) ∈ (Finset.univ : Finset D) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun j : Fin N => (⟨z j, Fintype.mem_piFinset.mp hz j⟩ : D)) hmap]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hfilt : (Finset.univ.filter fun j : Fin N => (⟨z j, Fintype.mem_piFinset.mp hz j⟩ : D) = d) =
        (Finset.univ.filter fun j : Fin N => z j = d.val) := by
      ext j; simp [Subtype.ext_iff]
    rw [hfilt]
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => z j = d.val), f (z j)
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => z j = d.val), f d.val := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [(Finset.mem_filter.mp hj).2]
      _ = ((typeOf z d : ℕ) : ℝ) * f d.val := by
            simp [typeOf, Finset.sum_const, nsmul_eq_mul]
  have hZD_decomp : (ZDiff A βD) ^ N =
      ∑ t ∈ Tall, ((fiber t).card : ℝ) * Real.exp (-βD * Lcost t) := by
    have h1 : (ZDiff A βD) ^ N = ∑ z ∈ WN, ∏ j : Fin N, Real.exp (-βD * A.cD (z j)) := by
      calc
        (ZDiff A βD) ^ N = ∏ _j : Fin N, ∑ d ∈ D, Real.exp (-βD * A.cD d) := by
          simp [ZDiff_def, D, Finset.prod_const]
        _ = ∑ z ∈ WN, ∏ j : Fin N, Real.exp (-βD * A.cD (z j)) :=
          Finset.prod_univ_sum (fun _ : Fin N => D) (fun (_ : Fin N) d => Real.exp (-βD * A.cD d))
    rw [h1]
    have hmaps : ∀ z ∈ WN, typeOf z ∈ Tall := by
      intro z _
      rw [Fintype.mem_piFinset]
      intro d
      rw [Finset.mem_range]
      dsimp only [typeOf]
      have hle : (Finset.univ.filter fun j : Fin N => z j = d.val).card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_filter_le _ _
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc
      ∑ z ∈ fiber t, ∏ j : Fin N, Real.exp (-βD * A.cD (z j))
          = ∑ _z ∈ fiber t, Real.exp (-βD * Lcost t) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            have hzW : z ∈ WN := (Finset.mem_filter.mp hz).1
            have hzt : typeOf z = t := (Finset.mem_filter.mp hz).2
            rw [← Real.exp_sum, ← Finset.mul_sum, hsum_by_type A.cD z hzW, hzt]
      _ = ((fiber t).card : ℝ) * Real.exp (-βD * Lcost t) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hTall_card : Tall.card = (N + 1) ^ D.card := by
    simp [Tall, Fintype.card_piFinset, Finset.prod_const]
  have hTall_ne : Tall.Nonempty := by
    rw [← Finset.card_pos, hTall_card]
    positivity
  obtain ⟨tstar, htstar_mem, htstar_max⟩ :=
    Finset.exists_max_image Tall (fun t => ((fiber t).card : ℝ) * Real.exp (-βD * Lcost t)) hTall_ne
  have hpigeon : (ZDiff A βD) ^ N ≤
      (((N + 1 : ℕ) : ℝ) ^ D.card) * (((fiber tstar).card : ℝ) * Real.exp (-βD * Lcost tstar)) := by
    rw [hZD_decomp]
    calc
      ∑ t ∈ Tall, ((fiber t).card : ℝ) * Real.exp (-βD * Lcost t)
          ≤ ∑ _t ∈ Tall, ((fiber tstar).card : ℝ) * Real.exp (-βD * Lcost tstar) :=
            Finset.sum_le_sum fun t ht => htstar_max t ht
      _ = (Tall.card : ℝ) * (((fiber tstar).card : ℝ) * Real.exp (-βD * Lcost tstar)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((N + 1 : ℕ) : ℝ) ^ D.card) * (((fiber tstar).card : ℝ) * Real.exp (-βD * Lcost tstar)) := by
            rw [hTall_card]; push_cast; rfl
  let aW : ℤ → ℤ := fun d => if h : d ∈ D then (A.cD_witness d h).choose else 0
  let bW : ℤ → ℤ := fun d => if h : d ∈ D then (A.cD_witness d h).choose_spec.2.choose else 0
  have hW_spec : ∀ d ∈ D, aW d ∈ A.M ∧ bW d ∈ A.M ∧ aW d - bW d = d ∧ A.cM (aW d) + A.cM (bW d) = A.cD d := by
    intro d hd
    have ha := (A.cD_witness d hd).choose_spec.1
    have hb := (A.cD_witness d hd).choose_spec.2.choose_spec
    simp only [aW, bW, hd, dite_true]
    exact ⟨ha, hb.1, hb.2.1, hb.2.2⟩
  let V : Finset (Fin (N + N) → ℤ) := costShell A (N + N) (Lcost tstar)
  have hdiff_lb : ((fiber tstar).card : ℝ) ^ 2 ≤ ((V - V).card : ℝ) := by
    let mkX : (Fin N → ℤ) × (Fin N → ℤ) → (Fin (N + N) → ℤ) :=
      fun p k => if h : k.val < N then aW (p.1 ⟨k.val, h⟩) else bW (p.2 ⟨k.val - N, by omega⟩)
    let mkY : (Fin N → ℤ) × (Fin N → ℤ) → (Fin (N + N) → ℤ) :=
      fun p k => if h : k.val < N then bW (p.1 ⟨k.val, h⟩) else aW (p.2 ⟨k.val - N, by omega⟩)
    let mkDiff : (Fin N → ℤ) × (Fin N → ℤ) → (Fin (N + N) → ℤ) := fun p => mkX p - mkY p
    have hmem_X : ∀ p ∈ fiber tstar ×ˢ fiber tstar, mkX p ∈ V := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1W : p.1 ∈ WN := (Finset.mem_filter.mp hp1).1
      have h1t : typeOf p.1 = tstar := (Finset.mem_filter.mp hp1).2
      have h2W : p.2 ∈ WN := (Finset.mem_filter.mp hp2).1
      have h2t : typeOf p.2 = tstar := (Finset.mem_filter.mp hp2).2
      dsimp only [V]
      rw [costShell_def, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun k => ?_, ?_⟩
      · dsimp only [mkX]
        split_ifs with hk
        · exact (hW_spec _ (Fintype.mem_piFinset.mp h1W ⟨k.val, hk⟩)).1
        · exact (hW_spec _ (Fintype.mem_piFinset.mp h2W ⟨k.val - N, by omega⟩)).2.1
      · rw [Fin.sum_univ_add]
        have hL1 : ∑ i : Fin N, A.cM (mkX p (Fin.castAdd N i)) = ∑ i : Fin N, A.cM (aW (p.1 i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mkX, Fin.val_castAdd, i.isLt, dite_true]
        have hL2 : ∑ i : Fin N, A.cM (mkX p (Fin.natAdd N i)) = ∑ i : Fin N, A.cM (bW (p.2 i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hge : ¬ (N + i.val < N) := by omega
          simp only [mkX, Fin.val_natAdd, hge, dite_false]
          have hsub : (⟨N + i.val - N, by omega⟩ : Fin N) = i := by ext; simp
          rw [hsub]
        rw [hL1, hL2, hsum_by_type (fun d => A.cM (aW d)) p.1 h1W,
            hsum_by_type (fun d => A.cM (bW d)) p.2 h2W, h1t, h2t, ← Finset.sum_add_distrib]
        refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
        have hadd := (hW_spec d.val d.2).2.2.2
        rw [← mul_add, hadd]
    have hmem_Y : ∀ p ∈ fiber tstar ×ˢ fiber tstar, mkY p ∈ V := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1W : p.1 ∈ WN := (Finset.mem_filter.mp hp1).1
      have h1t : typeOf p.1 = tstar := (Finset.mem_filter.mp hp1).2
      have h2W : p.2 ∈ WN := (Finset.mem_filter.mp hp2).1
      have h2t : typeOf p.2 = tstar := (Finset.mem_filter.mp hp2).2
      dsimp only [V]
      rw [costShell_def, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun k => ?_, ?_⟩
      · dsimp only [mkY]
        split_ifs with hk
        · exact (hW_spec _ (Fintype.mem_piFinset.mp h1W ⟨k.val, hk⟩)).2.1
        · exact (hW_spec _ (Fintype.mem_piFinset.mp h2W ⟨k.val - N, by omega⟩)).1
      · rw [Fin.sum_univ_add]
        have hL1 : ∑ i : Fin N, A.cM (mkY p (Fin.castAdd N i)) = ∑ i : Fin N, A.cM (bW (p.1 i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mkY, Fin.val_castAdd, i.isLt, dite_true]
        have hL2 : ∑ i : Fin N, A.cM (mkY p (Fin.natAdd N i)) = ∑ i : Fin N, A.cM (aW (p.2 i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hge : ¬ (N + i.val < N) := by omega
          simp only [mkY, Fin.val_natAdd, hge, dite_false]
          have hsub : (⟨N + i.val - N, by omega⟩ : Fin N) = i := by ext; simp
          rw [hsub]
        rw [hL1, hL2, hsum_by_type (fun d => A.cM (bW d)) p.1 h1W,
            hsum_by_type (fun d => A.cM (aW d)) p.2 h2W, h1t, h2t, ← Finset.sum_add_distrib]
        refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
        have hadd := (hW_spec d.val d.2).2.2.2
        rw [← mul_add, add_comm, hadd]
    have hcard_nat : (fiber tstar ×ˢ fiber tstar).card ≤ (V - V).card := by
      refine Finset.card_le_card_of_injOn mkDiff ?_ ?_
      · intro p hp
        exact Finset.sub_mem_sub (hmem_X p hp) (hmem_Y p hp)
      · intro p hp q hq heq
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hp1W := (Finset.mem_filter.mp hp1).1
        have hp2W := (Finset.mem_filter.mp hp2).1
        have hq1W := (Finset.mem_filter.mp hq1).1
        have hq2W := (Finset.mem_filter.mp hq2).1
        ext i
        · have hk := congrFun heq (Fin.castAdd N i)
          simp only [mkDiff, Pi.sub_apply, mkX, mkY, Fin.val_castAdd, i.isLt, dite_true] at hk
          have hp_d := (hW_spec _ (Fintype.mem_piFinset.mp hp1W i)).2.2.1
          have hq_d := (hW_spec _ (Fintype.mem_piFinset.mp hq1W i)).2.2.1
          change aW (p.1 i) - bW (p.1 i) = aW (q.1 i) - bW (q.1 i) at hk
          linarith
        · have hk := congrFun heq (Fin.natAdd N i)
          have hge : ¬ (N + i.val < N) := by omega
          simp only [mkDiff, Pi.sub_apply, mkX, mkY, Fin.val_natAdd, hge, dite_false] at hk
          have hp_d := (hW_spec _ (Fintype.mem_piFinset.mp hp2W i)).2.2.1
          have hq_d := (hW_spec _ (Fintype.mem_piFinset.mp hq2W i)).2.2.1
          have hsub : (⟨N + i.val - N, by omega⟩ : Fin N) = i := by ext; simp
          rw [hsub] at hk
          linarith
    rw [Finset.card_product] at hcard_nat
    have hcast : ((fiber tstar).card : ℝ) * ((fiber tstar).card : ℝ) ≤ ((V - V).card : ℝ) := by
      exact_mod_cast hcard_nat
    linarith [sq ((fiber tstar).card : ℝ)]
  have hfib_sq : (ZDiff A βD) ^ (2 * N) ≤
      (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * (((fiber tstar).card : ℝ) ^ 2 * Real.exp (-2 * βD * Lcost tstar)) := by
    have hsq := mul_self_le_mul_self (pow_nonneg hZD_pos.le N) hpigeon
    have hexp2 : Real.exp (-βD * Lcost tstar) * Real.exp (-βD * Lcost tstar) = Real.exp (-2 * βD * Lcost tstar) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow2 : (ZDiff A βD) ^ N * (ZDiff A βD) ^ N = (ZDiff A βD) ^ (2 * N) := by
      rw [← pow_add, two_mul]
    have hN2 : (((N + 1 : ℕ) : ℝ) ^ D.card) * (((N + 1 : ℕ) : ℝ) ^ D.card) =
        ((N + 1 : ℕ) : ℝ) ^ (2 * D.card) := by
      rw [← pow_add, two_mul]
    calc
      (ZDiff A βD) ^ (2 * N) = (ZDiff A βD) ^ N * (ZDiff A βD) ^ N := hpow2.symm
      _ ≤ ((((N + 1 : ℕ) : ℝ) ^ D.card) * (((fiber tstar).card : ℝ) * Real.exp (-βD * Lcost tstar))) *
          ((((N + 1 : ℕ) : ℝ) ^ D.card) * (((fiber tstar).card : ℝ) * Real.exp (-βD * Lcost tstar))) := hsq
      _ = ((((N + 1 : ℕ) : ℝ) ^ D.card) * (((N + 1 : ℕ) : ℝ) ^ D.card)) *
          ((((fiber tstar).card : ℝ) ^ 2) * (Real.exp (-βD * Lcost tstar) * Real.exp (-βD * Lcost tstar))) := by ring
      _ = (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * (((fiber tstar).card : ℝ) ^ 2 * Real.exp (-2 * βD * Lcost tstar)) := by
          rw [hN2, hexp2]
  have hcher := card_costShell_add_chernoff A (N + N) (Lcost tstar) βS hβS
  have hcher_pow : ((V + V).card : ℝ) ^ R * Real.exp (-2 * βD * Lcost tstar) ≤
      ((ZSum A βS) ^ R) ^ (2 * N) := by
    have hnn : 0 ≤ ((V + V).card : ℝ) * Real.exp (-2 * βS * Lcost tstar) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hrp := Real.rpow_le_rpow hnn hcher hR.le
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.rpow_natCast, ← Real.rpow_mul hZS_pos.le] at hrp
    have hexp_eq : -2 * βS * Lcost tstar * R = -2 * βD * Lcost tstar := by dsimp only [βD]; ring
    rw [hexp_eq] at hrp
    have hrhs_eq : (ZSum A βS) ^ (((N + N : ℕ) : ℝ) * R) = ((ZSum A βS) ^ R) ^ (2 * N) := by
      rw [← Real.rpow_natCast ((ZSum A βS) ^ R), ← Real.rpow_mul hZS_pos.le]
      congr 1
      push_cast; ring
    rw [← hrhs_eq]
    exact hrp
  have hV_strict : ((V + V).card : ℝ) ^ R < ((V - V).card : ℝ) := by
    have hEpos : 0 < Real.exp (-2 * βD * Lcost tstar) := Real.exp_pos _
    have h1 : (ZDiff A βD) ^ (2 * N) ≤
        (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * (((V - V).card : ℝ) * Real.exp (-2 * βD * Lcost tstar)) := by
      refine hfib_sq.trans ?_
      have hfac : 0 ≤ (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hdiff_lb hEpos.le
      exact mul_le_mul_of_nonneg_left hmul hfac
    have hratio_pow : (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * ((ZSum A βS) ^ R) ^ (2 * N) < (ZDiff A βD) ^ (2 * N) := by
      have hbase2N : 0 < ((ZSum A βS) ^ R) ^ (2 * N) := pow_pos hbase_pos (2 * N)
      have hN_lt' : (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) < ratio ^ (2 * N) := by
        simpa [pow_mul] using hN_lt
      have hrp : ratio ^ (2 * N) = (ZDiff A βD) ^ (2 * N) / ((ZSum A βS) ^ R) ^ (2 * N) := by
        dsimp only [ratio, βD]
        rw [div_pow]
      rw [hrp, lt_div_iff₀ hbase2N] at hN_lt'
      exact hN_lt'
    have hchain : (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * (((V + V).card : ℝ) ^ R * Real.exp (-2 * βD * Lcost tstar)) <
        (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * (((V - V).card : ℝ) * Real.exp (-2 * βD * Lcost tstar)) := by
      calc
        (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * (((V + V).card : ℝ) ^ R * Real.exp (-2 * βD * Lcost tstar))
            ≤ (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * ((ZSum A βS) ^ R) ^ (2 * N) :=
              mul_le_mul_of_nonneg_left hcher_pow (by positivity)
        _ < (ZDiff A βD) ^ (2 * N) := hratio_pow
        _ ≤ (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) * (((V - V).card : ℝ) * Real.exp (-2 * βD * Lcost tstar)) := h1
    have hNpos : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) ^ (2 * D.card)) := by positivity
    have hlt2 := lt_of_mul_lt_mul_left hchain hNpos.le
    exact lt_of_mul_lt_mul_right hlt2 hEpos.le
  let Q : ℤ := 4 * A.B + 1
  let S : Finset ℤ := V.image (baseQProj Q)
  have hV_ne : V.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub_e : V - V = ∅ := by simp [hempty]
    have h0 : ((V - V).card : ℝ) = 0 := by simp [hsub_e]
    have hnn : 0 ≤ ((V + V).card : ℝ) ^ R := Real.rpow_nonneg (Nat.cast_nonneg _) R
    linarith
  have hS_ne : S.Nonempty := hV_ne.image _
  have hS_add : (S + S).card ≤ (V + V).card := by
    have hsub : S + S ⊆ (V + V).image (baseQProj Q) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      rw [← baseQProj_add]
      exact Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add hx hy, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hS_sub : (V - V).card ≤ (S - S).card := by
    have heq : S - S = (V - V).image (baseQProj Q) := by
      ext z
      simp only [Finset.mem_sub, Finset.mem_image, S]
      constructor
      · rintro ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by simpa [Pi.sub_def] using baseQProj_sub (Q := Q) x y⟩
      · rintro ⟨d, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨baseQProj Q x, ⟨x, hx, rfl⟩, baseQProj Q y, ⟨y, hy, rfl⟩, by simpa [Pi.sub_def] using (baseQProj_sub (Q := Q) x y).symm⟩
    rw [heq]
    have hinj : Set.InjOn (baseQProj Q) ((V - V : Finset (Fin (N + N) → ℤ)) : Set (Fin (N + N) → ℤ)) := by
      intro u hu v hv huv
      have hbound : ∀ w ∈ (V - V : Finset (Fin (N + N) → ℤ)), ∀ j, |w j| ≤ A.B := by
        intro w hw j
        rcases Finset.mem_sub.mp hw with ⟨x, hx, y, hy, rfl⟩
        dsimp only [V] at hx hy
        rw [costShell_def] at hx hy
        have hxM := A.hM_mem (x j) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 j)
        have hyM := A.hM_mem (y j) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 j)
        rw [Pi.sub_apply, abs_le]
        constructor <;> linarith
      exact baseQProj_injOn_diffs A.hB (by dsimp only [Q]; linarith [A.hB])
        (hbound u (Finset.mem_coe.mp hu)) (hbound v (Finset.mem_coe.mp hv)) huv
    rw [Finset.card_image_of_injOn hinj]
  refine ⟨S, hS_ne, ?_⟩
  have hS_add_r : ((S + S).card : ℝ) ^ R ≤ ((V + V).card : ℝ) ^ R :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_add) hR.le
  have hS_sub_r : ((V - V).card : ℝ) ≤ ((S - S).card : ℝ) := by exact_mod_cast hS_sub
  linarith

end C3eDual

end
