module

public import C3eDual.FreimanLattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import C3eDual.Semigroup72

public section

namespace C3eDual

open scoped Pointwise BigOperators

def sumFinset (X Y : Finset ℤ) : Finset ℤ := Finset.image₂ (· + ·) X Y

theorem sumFinset_def (X Y : Finset ℤ) :
    sumFinset X Y = Finset.image₂ (· + ·) X Y := by rfl

def diffFinset (X Y : Finset ℤ) : Finset ℤ := Finset.image₂ (· - ·) X Y

theorem diffFinset_def (X Y : Finset ℤ) :
    diffFinset X Y = Finset.image₂ (· - ·) X Y := by rfl

def GHRAdmissible (theta : ℝ) : Prop :=
  ∀ K : ℝ, 1 < K → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X Y : Finset ℤ,
    X.Nonempty ∧ Y.Nonempty ∧
    N ≤ X.card ∧
    ((sumFinset X Y).card : ℝ) ≤ K * (X.card : ℝ) ∧
    c * ((sumFinset X Y).card : ℝ) ^ theta ≤ ((diffFinset X Y).card : ℝ)

theorem GHRAdmissible_def (theta : ℝ) :
    GHRAdmissible theta =
      (∀ K : ℝ, 1 < K → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X Y : Finset ℤ,
        X.Nonempty ∧ Y.Nonempty ∧
        N ≤ X.card ∧
        ((sumFinset X Y).card : ℝ) ≤ K * (X.card : ℝ) ∧
        c * ((sumFinset X Y).card : ℝ) ^ theta ≤ ((diffFinset X Y).card : ℝ)) := by rfl

noncomputable def C3a : ℝ := sSup {theta : ℝ | GHRAdmissible theta}

theorem C3a_def : C3a = sSup {theta : ℝ | GHRAdmissible theta} := by rfl

private theorem sumFinset_eq_add (X Y : Finset ℤ) : sumFinset X Y = X + Y := by
  ext z; simp [sumFinset_def, Finset.mem_image₂, Finset.mem_add]

private theorem diffFinset_eq_sub (X Y : Finset ℤ) : diffFinset X Y = X - Y := by
  ext z; simp [diffFinset_def, Finset.mem_image₂, Finset.mem_sub]

private theorem card_le_sum_left {X Y : Finset ℤ} (hY : Y.Nonempty) :
    X.card ≤ (X + Y).card := by
  rcases hY with ⟨y, hy⟩
  calc X.card = (X.image (· + y)).card :=
        (Finset.card_image_of_injective _ (add_left_injective y)).symm
    _ ≤ (X + Y).card := Finset.card_le_card fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact Finset.add_mem_add hx hy

private theorem card_le_sum_right {X Y : Finset ℤ} (hX : X.Nonempty) :
    Y.card ≤ (X + Y).card := by
  rcases hX with ⟨x, hx⟩
  calc Y.card = (Y.image (x + ·)).card :=
        (Finset.card_image_of_injective _ (add_right_injective x)).symm
    _ ≤ (X + Y).card := Finset.card_le_card fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact Finset.add_mem_add hx hy

theorem bddAbove_GHRAdmissible : BddAbove {theta : ℝ | GHRAdmissible theta} := by
  refine ⟨2, fun theta htheta => ?_⟩
  by_contra hgt
  push Not at hgt
  change GHRAdmissible theta at htheta
  rw [GHRAdmissible_def] at htheta
  rcases htheta 2 (by norm_num) with ⟨c, hc, hfam⟩
  let t : ℝ := theta - 2
  have ht : 0 < t := by dsimp only [t]; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / c < (N : ℝ) ^ t := by
    let a : ℝ := (1 / c) ^ (1 / t)
    refine ⟨Nat.ceil a + 1, ?_⟩
    have ha_nn : 0 ≤ a := Real.rpow_nonneg (by positivity) _
    have hlt : a < ((Nat.ceil a + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil a]
    have h1 : a ^ t = 1 / c := by
      dsimp only [a]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / c), one_div_mul_cancel ht.ne', Real.rpow_one]
    calc 1 / c = a ^ t := h1.symm
      _ < ((Nat.ceil a + 1 : ℕ) : ℝ) ^ t := Real.rpow_lt_rpow ha_nn hlt ht
  rcases hfam N with ⟨X, Y, hX, hY, hNX, _, hdiff⟩
  rw [sumFinset_eq_add, diffFinset_eq_sub] at hdiff
  have hs_ge_X : X.card ≤ (X + Y).card := card_le_sum_left hY
  have hs_ge_Y : Y.card ≤ (X + Y).card := card_le_sum_right hX
  have hsub_le : (X - Y).card ≤ (X + Y).card * (X + Y).card :=
    (Finset.card_sub_le).trans (Nat.mul_le_mul hs_ge_X hs_ge_Y)
  have hs_pos : (0 : ℝ) < ((X + Y).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hX).trans_le hs_ge_X
  have hsplit : ((X + Y).card : ℝ) ^ theta = ((X + Y).card : ℝ) ^ t * ((X + Y).card : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_add hs_pos]; congr 1; dsimp only [t]; ring
  have hsub_r : ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact_mod_cast hsub_le
  have hpow2_pos : 0 < ((X + Y).card : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hs_pos _
  have hst : c * ((X + Y).card : ℝ) ^ t ≤ 1 := by
    have : c * (((X + Y).card : ℝ) ^ t * ((X + Y).card : ℝ) ^ (2 : ℝ)) ≤ ((X + Y).card : ℝ) ^ (2 : ℝ) := by
      rw [← hsplit]; exact hdiff.trans hsub_r
    nlinarith
  have hNs : (N : ℝ) ≤ ((X + Y).card : ℝ) := by exact_mod_cast hNX.trans hs_ge_X
  have hmono : (N : ℝ) ^ t ≤ ((X + Y).card : ℝ) ^ t := Real.rpow_le_rpow (Nat.cast_nonneg _) hNs ht.le
  have : 1 / c < ((X + Y).card : ℝ) ^ t := hN.trans_le hmono
  have : 1 < c * ((X + Y).card : ℝ) ^ t := by rwa [div_lt_iff₀ hc, mul_comm] at this
  linarith

theorem ghr_baseQ_admissible {U : Finset ℤ} {a : ℤ}
    (ha : 1 ≤ a) (hUne : U.Nonempty) (hUmem : ∀ u ∈ U, 0 ≤ u ∧ u ≤ a)
    (hds : (U + U).card < (U - U).card) :
    GHRAdmissible (1 + Real.log (((U - U).card : ℝ) / ((U + U).card : ℝ)) / Real.log ((2 * a + 1 : ℤ) : ℝ)) := by
  classical
  let q : ℤ := 2 * a + 1
  have hq_ge3 : 3 ≤ q := by dsimp only [q]; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  let s : ℕ := (U + U).card
  let d : ℕ := (U - U).card
  have hs_pos : 0 < s := Finset.card_pos.mpr (by
    rcases hUne with ⟨u, hu⟩; exact ⟨u + u, Finset.add_mem_add hu hu⟩)
  have hs_ge2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s = 1 := by omega
    have hU1 : U.card = 1 := by
      have hle : U.card ≤ s := card_le_sum_left hUne
      have hpos : 0 < U.card := Finset.card_pos.mpr hUne
      omega
    rcases Finset.card_eq_one.mp hU1 with ⟨u, rfl⟩
    have : ({u} - {u} : Finset ℤ).card = 1 := by simp
    omega
  have hd_le_q : (d : ℤ) ≤ q := by
    have hsub : U - U ⊆ Finset.Icc (-a) a := by
      intro z hz
      rcases Finset.mem_sub.mp hz with ⟨x, hx, y, hy, rfl⟩
      have hx' := hUmem x hx; have hy' := hUmem y hy
      rw [Finset.mem_Icc]; constructor <;> omega
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    dsimp only [d, q]; omega
  have hs_lt_q : (s : ℤ) < q := by omega
  let θ : ℝ := 1 + Real.log ((d : ℝ) / (s : ℝ)) / Real.log (q : ℝ)
  have hθ_gt1 : 1 < θ := by
    dsimp only [θ]
    have hds_r : (1 : ℝ) < (d : ℝ) / (s : ℝ) := by
      rw [one_lt_div (by exact_mod_cast hs_pos)]
      exact_mod_cast hds
    have : 0 < Real.log ((d : ℝ) / (s : ℝ)) := Real.log_pos hds_r
    have : 0 < Real.log ((d : ℝ) / (s : ℝ)) / Real.log (q : ℝ) := div_pos this hlogq_pos
    linarith
  have hθ_pos : 0 < θ := by linarith
  have hq_rpow : (q : ℝ) ^ θ = (q : ℝ) * ((d : ℝ) / (s : ℝ)) := by
    dsimp only [θ]
    rw [Real.rpow_add hq_pos, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq_pos.ne',
        Real.exp_log (div_pos (by exact_mod_cast (hs_pos.trans hds)) (by exact_mod_cast hs_pos))]
  rw [GHRAdmissible_def]
  intro K hK
  have hK1 : 0 < K - 1 := by linarith
  let Cfac : ℝ := (3 * K) / (K - 1)
  have hCfac_pos : 0 < Cfac := by dsimp only [Cfac]; positivity
  refine ⟨1 / (2 * Cfac ^ θ), by positivity, fun N => ?_⟩
  have hqs_gt1 : (1 : ℝ) < (q : ℝ) / (s : ℝ) := by
    rw [one_lt_div (by exact_mod_cast hs_pos)]; exact_mod_cast hs_lt_q
  obtain ⟨k1, hk1⟩ : ∃ k : ℕ, (N : ℝ) ≤ (q : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)
      (show (1 : ℝ) / (q : ℝ) < 1 by rw [div_lt_one hq_pos]; exact hq_gt1)
    refine ⟨k, ?_⟩
    rw [one_div, inv_pow, inv_lt_comm₀ (pow_pos hq_pos k) (by positivity)] at hk
    simp only [one_div, inv_inv] at hk
    linarith
  obtain ⟨k2, hk2⟩ : ∃ k : ℕ, (2 : ℝ) ≤ ((q : ℝ) / (s : ℝ)) ^ k := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (s : ℝ) / (q : ℝ) < 1 by rw [div_lt_one hq_pos]; exact_mod_cast hs_lt_q)
    refine ⟨k, ?_⟩
    have hinv : ((s : ℝ) / (q : ℝ)) ^ k = (((q : ℝ) / (s : ℝ)) ^ k)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, one_div, inv_lt_inv₀ (pow_pos (by linarith) k) (by norm_num)] at hk
    linarith
  let k : ℕ := max k1 k2
  have hqk_ge_N : (N : ℝ) ≤ (q : ℝ) ^ k :=
    hk1.trans (pow_le_pow_right₀ hq_gt1.le (le_max_left _ _))
  have hqk_ge_2sk : 2 * (s : ℝ) ^ k ≤ (q : ℝ) ^ k := by
    have h1 : (2 : ℝ) ≤ ((q : ℝ) / (s : ℝ)) ^ k :=
      hk2.trans (pow_le_pow_right₀ hqs_gt1.le (le_max_right _ _))
    rw [div_pow, le_div_iff₀ (pow_pos (by exact_mod_cast hs_pos) k)] at h1
    exact h1
  let Qk : ℤ := q ^ k
  have hQk_pos : 0 < Qk := pow_pos (by omega) k
  have hQk_ge_2sk_nat : 2 * s ^ k ≤ Qk.natAbs := by
    have hQk_eq : ((Qk.natAbs : ℕ) : ℝ) = (Qk : ℝ) := by
      have h1 : (Qk.natAbs : ℤ) = Qk := Int.natAbs_of_nonneg hQk_pos.le
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simpa using h2
    have h1 : ((2 * s ^ k : ℕ) : ℝ) ≤ ((Qk.natAbs : ℕ) : ℝ) := by
      rw [hQk_eq]; dsimp only [Qk]; push_cast; exact hqk_ge_2sk
    exact_mod_cast h1
  let m : ℕ := Qk.natAbs / (s ^ k)
  have hm_ge2 : 2 ≤ m := Nat.le_div_iff_mul_le (pow_pos hs_pos k) |>.mpr hQk_ge_2sk_nat
  have hm_mul_le : m * s ^ k ≤ Qk.natAbs := Nat.div_mul_le_self _ _
  have hm_ge_half : (Qk : ℝ) / (2 * (s : ℝ) ^ k) ≤ (m : ℝ) := by
    have hdiv : Qk.natAbs < (m + 1) * s ^ k := by
      dsimp only [m]
      have := Nat.lt_div_mul_add (a := Qk.natAbs) (b := s ^ k) (pow_pos hs_pos k)
      linarith
    have hQk_eq : ((Qk.natAbs : ℕ) : ℝ) = (Qk : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hQk_pos.le]
    have h1 : (Qk : ℝ) < ((m : ℝ) + 1) * (s : ℝ) ^ k := by
      rw [← hQk_eq]; exact_mod_cast hdiv
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hsk_pos : (0 : ℝ) < (s : ℝ) ^ k := pow_pos (by exact_mod_cast hs_pos) k
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let L : ℕ := max (Nat.ceil ((2 * (Qk : ℝ)) / (K - 1))) Qk.natAbs
  have hL_ge_N : N ≤ L := by
    have hN_le_Qk : N ≤ Qk.natAbs := by
      have hQk_eq : ((Qk.natAbs : ℕ) : ℝ) = (Qk : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hQk_pos.le]
      exact_mod_cast (hQk_eq.symm ▸ (by dsimp only [Qk]; push_cast; exact hqk_ge_N : (N : ℝ) ≤ (Qk : ℝ)))
    exact hN_le_Qk.trans (le_max_right _ _)
  have hL_ge_2Qk : 2 * (Qk : ℝ) ≤ (K - 1) * (L : ℝ) := by
    have h1 : (2 * (Qk : ℝ)) / (K - 1) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_le_iff₀ hK1] at h1
    linarith
  let Bk : Finset ℤ := (Fintype.piFinset fun _ : Fin k => U).image (baseQProj q)
  have hBk_ne : Bk.Nonempty := by
    rcases hUne with ⟨u, hu⟩
    exact ⟨baseQProj q (fun _ => u), Finset.mem_image.mpr
      ⟨fun _ => u, Fintype.mem_piFinset.mpr fun _ => hu, rfl⟩⟩
  have hBk_range : ∀ b ∈ Bk, 0 ≤ b ∧ 2 * b < Qk := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    rw [baseQProj_def]
    have hv' := Fintype.mem_piFinset.mp hv
    have hgeom : (q - 1) * ∑ j : Fin k, q ^ j.val = q ^ k - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => q ^ j) k]
      exact mul_geom_sum q k
    have hnn : 0 ≤ ∑ j : Fin k, v j * q ^ j.val :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hUmem _ (hv' j)).1 (pow_nonneg (by omega) _)
    have hub : 2 * ∑ j : Fin k, v j * q ^ j.val ≤ (q - 1) * ∑ j : Fin k, q ^ j.val := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : 2 * v j ≤ q - 1 := by have := (hUmem _ (hv' j)).2; dsimp only [q]; omega
      have hqp : 0 ≤ q ^ j.val := pow_nonneg (by omega) _
      nlinarith
    exact ⟨hnn, by dsimp only [Qk]; linarith⟩
  have hBk_add_card : (Bk + Bk).card ≤ s ^ k := by
    have hsub : Bk + Bk ⊆ (Fintype.piFinset fun _ : Fin k => U + U).image (baseQProj q) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨b1, hb1, b2, hb2, rfl⟩
      rcases Finset.mem_image.mp hb1 with ⟨v1, hv1, rfl⟩
      rcases Finset.mem_image.mp hb2 with ⟨v2, hv2, rfl⟩
      refine Finset.mem_image.mpr ⟨fun j => v1 j + v2 j, ?_, baseQProj_add v1 v2⟩
      rw [Fintype.mem_piFinset]
      intro j
      exact Finset.add_mem_add (Fintype.mem_piFinset.mp hv1 j) (Fintype.mem_piFinset.mp hv2 j)
    calc (Bk + Bk).card ≤ ((Fintype.piFinset fun _ : Fin k => U + U).image (baseQProj q)).card :=
          Finset.card_le_card hsub
      _ ≤ (Fintype.piFinset fun _ : Fin k => U + U).card := Finset.card_image_le
      _ = s ^ k := by simp [s, Fintype.card_piFinset, Finset.prod_const]
  have hBk_sub_card : (Bk - Bk).card = d ^ k := by
    have heq : Bk - Bk = (Fintype.piFinset fun _ : Fin k => U - U).image (baseQProj q) := by
      ext z
      simp only [Finset.mem_sub, Finset.mem_image, Fintype.mem_piFinset, Bk]
      constructor
      · rintro ⟨_, ⟨v1, hv1, rfl⟩, _, ⟨v2, hv2, rfl⟩, rfl⟩
        exact ⟨fun j => v1 j - v2 j, fun j => ⟨v1 j, hv1 j, v2 j, hv2 j, rfl⟩, baseQProj_sub v1 v2⟩
      · rintro ⟨w, hw, rfl⟩
        choose v1 hv1 v2 hv2 hsub using hw
        exact ⟨baseQProj q v1, ⟨v1, hv1, rfl⟩, baseQProj q v2, ⟨v2, hv2, rfl⟩, by
          rw [← baseQProj_sub]; congr 1; funext j; exact hsub j⟩
    rw [heq, Finset.card_image_of_injOn]
    · simp [d, Fintype.card_piFinset, Finset.prod_const]
    · intro w1 hw1 w2 hw2 hproj
      have hbd : ∀ w ∈ (Fintype.piFinset fun _ : Fin k => U - U), ∀ j, |w j| ≤ a := by
        intro w hw j
        rcases Finset.mem_sub.mp (Fintype.mem_piFinset.mp hw j) with ⟨x, hx, y, hy, hxy⟩
        have hx' := hUmem x hx; have hy' := hUmem y hy
        rw [← hxy, abs_le]; constructor <;> omega
      exact baseQProj_injOn_diffs (by omega) (by dsimp only [q]; omega)
        (hbd w1 (Finset.mem_coe.mp hw1)) (hbd w2 (Finset.mem_coe.mp hw2)) hproj
  let I_L : Finset ℤ := Finset.Icc 1 (L : ℤ)
  let shifts : Finset ℤ := (Finset.Icc 1 m).biUnion fun i => Bk.image fun b => (L : ℤ) + (i : ℤ) * Qk + b
  let X : Finset ℤ := I_L ∪ shifts
  have hIL_card : I_L.card = L := by
    dsimp only [I_L]; rw [Int.card_Icc]; omega
  have hX_card : L ≤ X.card := by
    rw [← hIL_card]; exact Finset.card_le_card Finset.subset_union_left
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by
    have hLpos : 0 < L := lt_of_lt_of_le (Int.natAbs_pos.mpr hQk_pos.ne') (le_max_right _ _)
    omega)
  have hX_add_le : (X + Bk).card ≤ L + Qk.natAbs + m * s ^ k := by
    have hsub : X + Bk ⊆ Finset.Icc 1 ((L : ℤ) + Qk) ∪
        (Finset.Icc 1 m).biUnion fun i => (Bk + Bk).image fun z => (L : ℤ) + (i : ℤ) * Qk + z := by
      intro w hw
      rcases Finset.mem_add.mp hw with ⟨x, hx, b, hb, rfl⟩
      rcases Finset.mem_union.mp hx with hxI | hxS
      · apply Finset.mem_union_left
        rw [Finset.mem_Icc] at hxI ⊢
        have hb' := hBk_range b hb
        omega
      · apply Finset.mem_union_right
        rcases Finset.mem_biUnion.mp hxS with ⟨i, hi, hxi⟩
        rcases Finset.mem_image.mp hxi with ⟨b1, hb1, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr
          ⟨b1 + b, Finset.add_mem_add hb1 hb, by ring⟩⟩
    have h1 : (Finset.Icc (1 : ℤ) ((L : ℤ) + Qk)).card = L + Qk.natAbs := by
      rw [Int.card_Icc]
      have hQk_eq : (Qk.natAbs : ℤ) = Qk := Int.natAbs_of_nonneg hQk_pos.le
      omega
    have h2 : ((Finset.Icc 1 m).biUnion fun i => (Bk + Bk).image fun z => (L : ℤ) + (i : ℤ) * Qk + z).card ≤
        m * (Bk + Bk).card := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ i ∈ Finset.Icc 1 m, ((Bk + Bk).image fun z => (L : ℤ) + (i : ℤ) * Qk + z).card
          ≤ ∑ _i ∈ Finset.Icc 1 m, (Bk + Bk).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (Finset.Icc 1 m).card * (Bk + Bk).card := by simp
        _ = m * (Bk + Bk).card := by rw [Nat.card_Icc]; simp
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [h1] at h3
    have h4 : m * (Bk + Bk).card ≤ m * s ^ k := Nat.mul_le_mul_left m hBk_add_card
    omega
  have hX_add_K : ((X + Bk).card : ℝ) ≤ K * (X.card : ℝ) := by
    have hQk_eq : ((Qk.natAbs : ℕ) : ℝ) = (Qk : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hQk_pos.le]
    have h1 : ((X + Bk).card : ℝ) ≤ (L : ℝ) + 2 * (Qk : ℝ) := by
      have : (X + Bk).card ≤ L + 2 * Qk.natAbs := by omega
      have hcast : ((X + Bk).card : ℝ) ≤ (L : ℝ) + 2 * ((Qk.natAbs : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hX_r : (L : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX_card
    nlinarith
  have hX_sub_ge : m * d ^ k ≤ (X - Bk).card := by
    let block : ℕ → Finset ℤ := fun i => (Bk - Bk).image fun z => (L : ℤ) + (i : ℤ) * Qk + z
    have hsub : (Finset.Icc 1 m).biUnion block ⊆ X - Bk := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨i, hi, hwi⟩
      rcases Finset.mem_image.mp hwi with ⟨z, hz, rfl⟩
      rcases Finset.mem_sub.mp hz with ⟨b1, hb1, b2, hb2, rfl⟩
      refine Finset.mem_sub.mpr ⟨(L : ℤ) + (i : ℤ) * Qk + b1, ?_, b2, hb2, by ring⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨b1, hb1, rfl⟩⟩)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ) block := by
      intro i _ j _ hij
      change Disjoint (block i) (block j)
      rw [Finset.disjoint_left]
      intro w hwi hwj
      rcases Finset.mem_image.mp hwi with ⟨z1, hz1, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨z2, hz2, heq⟩
      rcases Finset.mem_sub.mp hz1 with ⟨a1, ha1, b1, hb1, rfl⟩
      rcases Finset.mem_sub.mp hz2 with ⟨a2, ha2, b2, hb2, rfl⟩
      have h1a := hBk_range a1 ha1; have h1b := hBk_range b1 hb1
      have h2a := hBk_range a2 ha2; have h2b := hBk_range b2 hb2
      have hdiff : ((i : ℤ) - (j : ℤ)) * Qk = (a2 - b2) - (a1 - b1) := by linarith
      have habs : |((i : ℤ) - (j : ℤ)) * Qk| < Qk := by
        rw [hdiff, abs_lt]; constructor <;> omega
      rw [abs_mul, abs_of_pos hQk_pos] at habs
      have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
      have hge1 : 1 ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs hne
      nlinarith
    have hcard_eq : ((Finset.Icc 1 m).biUnion block).card = m * d ^ k := by
      rw [Finset.card_biUnion hdisj]
      have heach : ∀ i ∈ Finset.Icc 1 m, (block i).card = d ^ k := fun i _ => by
        dsimp only [block]
        rw [Finset.card_image_of_injective _ (fun x y h => by omega), hBk_sub_card]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Icc]
      simp
    rw [← hcard_eq]
    exact Finset.card_le_card hsub
  have hsum_le_Cfac : ((X + Bk).card : ℝ) ≤ Cfac * (Qk : ℝ) := by
    have hQk_eq : ((Qk.natAbs : ℕ) : ℝ) = (Qk : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hQk_pos.le]
    have hQk_ge1 : (1 : ℝ) ≤ (Qk : ℝ) := by exact_mod_cast hQk_pos
    have hL_le : (L : ℝ) ≤ (2 * (Qk : ℝ)) / (K - 1) + (Qk : ℝ) := by
      dsimp only [L]
      rcases le_total (Nat.ceil ((2 * (Qk : ℝ)) / (K - 1))) Qk.natAbs with hle | hle
      · rw [max_eq_right hle, hQk_eq]
        have : 0 ≤ (2 * (Qk : ℝ)) / (K - 1) := by positivity
        linarith
      · rw [max_eq_left hle]
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ (2 * (Qk : ℝ)) / (K - 1) by positivity)
        linarith
    have h1 : ((X + Bk).card : ℝ) ≤ (L : ℝ) + 2 * (Qk : ℝ) := by
      have : (X + Bk).card ≤ L + 2 * Qk.natAbs := by omega
      have hcast : ((X + Bk).card : ℝ) ≤ (L : ℝ) + 2 * ((Qk.natAbs : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (2 * (Qk : ℝ)) / (K - 1) + 3 * (Qk : ℝ) ≤ Cfac * (Qk : ℝ) := by
      dsimp only [Cfac]
      have : (2 * (Qk : ℝ)) / (K - 1) + 3 * (Qk : ℝ) = ((3 * K - 1) / (K - 1)) * (Qk : ℝ) := by
        field_simp [hK1.ne']; ring
      rw [this]
      have : (3 * K - 1) / (K - 1) ≤ (3 * K) / (K - 1) := by
        rw [div_le_div_iff_of_pos_right hK1]; linarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    linarith
  have hQk_rpow : (Qk : ℝ) ^ θ = (Qk : ℝ) * ((d : ℝ) / (s : ℝ)) ^ k := by
    dsimp only [Qk]
    conv_lhs =>
      rw [Int.cast_pow, ← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_mul hq_pos.le,
          mul_comm (k : ℝ) θ, Real.rpow_mul hq_pos.le, Real.rpow_natCast, hq_rpow, mul_pow]
    rw [Int.cast_pow]
  have hdiff_final : (1 / (2 * Cfac ^ θ)) * ((X + Bk).card : ℝ) ^ θ ≤ ((X - Bk).card : ℝ) := by
    have hpow_le : ((X + Bk).card : ℝ) ^ θ ≤ (Cfac ^ θ) * ((Qk : ℝ) ^ θ) := by
      rw [← Real.mul_rpow hCfac_pos.le (by exact_mod_cast hQk_pos.le)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hsum_le_Cfac hθ_pos.le
    have hlhs_le : (1 / (2 * Cfac ^ θ)) * ((X + Bk).card : ℝ) ^ θ ≤ (1 / 2) * ((Qk : ℝ) ^ θ) := by
      have hCθ : 0 < Cfac ^ θ := Real.rpow_pos_of_pos hCfac_pos θ
      calc (1 / (2 * Cfac ^ θ)) * ((X + Bk).card : ℝ) ^ θ
          ≤ (1 / (2 * Cfac ^ θ)) * ((Cfac ^ θ) * ((Qk : ℝ) ^ θ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (1 / 2) * ((Qk : ℝ) ^ θ) := by field_simp [hCθ.ne']
    have hrhs_ge : (1 / 2) * ((Qk : ℝ) ^ θ) ≤ ((X - Bk).card : ℝ) := by
      rw [hQk_rpow, div_pow]
      have hsk_pos : (0 : ℝ) < (s : ℝ) ^ k := pow_pos (by exact_mod_cast hs_pos) k
      have h1 : (1 / 2) * ((Qk : ℝ) * ((d : ℝ) ^ k / (s : ℝ) ^ k)) =
          ((Qk : ℝ) / (2 * (s : ℝ) ^ k)) * ((d : ℝ) ^ k) := by field_simp [hsk_pos.ne']
      rw [h1]
      calc ((Qk : ℝ) / (2 * (s : ℝ) ^ k)) * ((d : ℝ) ^ k)
          ≤ (m : ℝ) * ((d : ℝ) ^ k) := mul_le_mul_of_nonneg_right hm_ge_half (by positivity)
        _ ≤ ((X - Bk).card : ℝ) := by exact_mod_cast hX_sub_ge
    exact hlhs_le.trans hrhs_ge
  refine ⟨X, Bk, hX_ne, hBk_ne, hL_ge_N.trans hX_card, ?_, ?_⟩
  · rw [sumFinset_eq_add]; exact hX_add_K
  · rw [sumFinset_eq_add, diffFinset_eq_sub]; exact hdiff_final

private theorem cauchy_schwarz_image_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (f : α → β) :
    D.card ^ 2 ≤ (D.image f).card * ((D ×ˢ D).filter fun xy => f xy.1 = f xy.2).card := by
  let Im := D.image f
  let fiber : β → Finset α := fun r => D.filter fun x => f x = r
  have hsum1 : ∑ r ∈ Im, (fiber r).card = D.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter D Im f
    have hmem : ∀ x ∈ D, f x ∈ Im := fun x hx => Finset.mem_image_of_mem f hx
    simpa [fiber, Finset.filter_true_of_mem hmem] using h1
  have hsum2 : ∑ r ∈ Im, (fiber r).card ^ 2 = ((D ×ˢ D).filter fun xy => f xy.1 = f xy.2).card := by
    have heach : ∀ r ∈ Im, (fiber r).card ^ 2 = ((D ×ˢ D).filter fun xy => f xy.1 = r ∧ f xy.2 = r).card := by
      intro r _
      rw [sq, ← Finset.card_product]
      congr 1; ext xy
      simp only [fiber, Finset.mem_product, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl heach]
    have hdisj : Set.PairwiseDisjoint (Im : Set β)
        (fun r => (D ×ˢ D).filter fun xy => f xy.1 = r ∧ f xy.2 = r) := by
      intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro xy h1 h2
      have hf1 := (Finset.mem_filter.mp h1).2.1
      have hf2 := (Finset.mem_filter.mp h2).2.1
      exact hne (hf1.symm.trans hf2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext xy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨r, _, hxy, h1, h2⟩; exact ⟨hxy, h1.trans h2.symm⟩
    · rintro ⟨hxy, h12⟩; exact ⟨f xy.1, Finset.mem_image_of_mem f hxy.1, hxy, rfl, h12.symm⟩
  have hCS_r : (∑ r ∈ Im, ((fiber r).card : ℝ)) ^ 2 ≤
      (Im.card : ℝ) * ∑ r ∈ Im, ((fiber r).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h1r : ∑ r ∈ Im, ((fiber r).card : ℝ) = (D.card : ℝ) := by exact_mod_cast hsum1
  have h2r : ∑ r ∈ Im, ((fiber r).card : ℝ) ^ 2 =
      (((D ×ˢ D).filter fun xy => f xy.1 = f xy.2).card : ℝ) := by exact_mod_cast hsum2
  rw [h1r, h2r] at hCS_r
  exact_mod_cast hCS_r

private theorem c3a_log_margin_step {R uRat qVal : ℝ} {d s m : ℕ}
    (hs : 2 ≤ s) (hd : 3 ≤ d) (hdm_gt_4sm : 4 * s ^ m < d ^ m)
    (hlim_gt : 2 - 1 / R < 2 - Real.log (s : ℝ) / Real.log (d : ℝ))
    (hratio_gt : (d : ℝ) ^ m / (4 * (s : ℝ) ^ m) < uRat)
    (hq_gt1 : 1 < qVal) (hq_lt : qVal < 4 * (d : ℝ) ^ m)
    (hm_ge : (2 * Real.log 4) / (((2 - Real.log (s : ℝ) / Real.log (d : ℝ)) - (2 - 1 / R)) * Real.log (d : ℝ)) < (m : ℝ)) :
    2 - 1 / R < 1 + Real.log uRat / Real.log qVal := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  let δ : ℝ := (2 - Real.log (s : ℝ) / Real.log (d : ℝ)) - (2 - 1 / R)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlog_num : (m : ℝ) * (Real.log (d : ℝ) - Real.log (s : ℝ)) - Real.log 4 < Real.log uRat := by
    have hpos : 0 < (d : ℝ) ^ m / (4 * (s : ℝ) ^ m) := by positivity
    have h1 := Real.log_lt_log hpos hratio_gt
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow] at h1
    linarith
  have hlog_den : Real.log qVal < (m : ℝ) * Real.log (d : ℝ) + Real.log 4 := by
    have h1 := Real.log_lt_log (by linarith) hq_lt
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    linarith
  have hlog_num_pos : 0 < (m : ℝ) * (Real.log (d : ℝ) - Real.log (s : ℝ)) - Real.log 4 := by
    have h1 : Real.log 4 < Real.log (((d : ℝ) / (s : ℝ)) ^ m) :=
      Real.log_lt_log (by norm_num) (by
        have : (4 : ℝ) * (s : ℝ) ^ m < (d : ℝ) ^ m := by exact_mod_cast hdm_gt_4sm
        rw [div_pow, lt_div_iff₀ (by positivity)]; exact this)
    rw [Real.log_pow, Real.log_div hd_pos.ne' hs_pos.ne'] at h1
    linarith
  have hlog_den_pos : 0 < Real.log qVal := Real.log_pos hq_gt1
  have hden2 : 0 < (m : ℝ) * Real.log (d : ℝ) + Real.log 4 := by positivity
  have hfrac_gt : ((m : ℝ) * (Real.log (d : ℝ) - Real.log (s : ℝ)) - Real.log 4) /
      ((m : ℝ) * Real.log (d : ℝ) + Real.log 4) < Real.log uRat / Real.log qVal := by
    rw [div_lt_div_iff₀ hden2 hlog_den_pos]
    nlinarith
  have h2 : 2 * Real.log 4 < δ * ((m : ℝ) * Real.log (d : ℝ)) := by
    have := (div_lt_iff₀ (mul_pos hδ_pos hlogd_pos)).mp hm_ge
    linarith
  have hgap_eq : (2 - Real.log (s : ℝ) / Real.log (d : ℝ)) -
      (1 + ((m : ℝ) * (Real.log (d : ℝ) - Real.log (s : ℝ)) - Real.log 4) /
        ((m : ℝ) * Real.log (d : ℝ) + Real.log 4)) =
      (Real.log 4 * (2 - Real.log (s : ℝ) / Real.log (d : ℝ))) /
        ((m : ℝ) * Real.log (d : ℝ) + Real.log 4) := by
    field_simp [hlogd_pos.ne', hden2.ne']; ring
  have hsmall : (Real.log 4 * (2 - Real.log (s : ℝ) / Real.log (d : ℝ))) /
      ((m : ℝ) * Real.log (d : ℝ) + Real.log 4) < δ := by
    rw [div_lt_iff₀ hden2]
    have hratio_pos : 0 < Real.log (s : ℝ) / Real.log (d : ℝ) := div_pos hlogs_pos hlogd_pos
    nlinarith
  dsimp only [δ] at hsmall
  linarith

theorem c3a_gt_two_sub_inv_of_finset {S : Finset ℤ} {R : ℝ}
    (hS : S.Nonempty) (hR : 1 < R)
    (hlt : ((S + S).card : ℝ) ^ R < ((S - S).card : ℝ)) :
    2 - 1 / R < C3a := by
  classical
  let s : ℕ := (S + S).card
  let d : ℕ := (S - S).card
  have hs_pos : 0 < s := Finset.card_pos.mpr (by
    rcases hS with ⟨u, hu⟩; exact ⟨u + u, Finset.add_mem_add hu hu⟩)
  have hs_ge2 : 2 ≤ s := by
    by_contra h1
    have hs1 : s = 1 := by omega
    have hS1 : S.card = 1 := by
      have := card_le_sum_left (X := S) hS
      have := Finset.card_pos.mpr hS
      omega
    rcases Finset.card_eq_one.mp hS1 with ⟨u, rfl⟩
    have hd1 : d = 1 := by dsimp only [d]; simp
    have hlt' : (s : ℝ) ^ R < (d : ℝ) := hlt
    rw [hs1, hd1] at hlt'
    simp only [Nat.cast_one, Real.one_rpow, lt_self_iff_false] at hlt'
  have hsd_lt : (s : ℝ) < (d : ℝ) := by
    have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge2
    have : (s : ℝ) ^ (1 : ℝ) < (s : ℝ) ^ R := Real.rpow_lt_rpow_of_exponent_lt hs_gt1 hR
    rw [Real.rpow_one] at this
    exact this.trans hlt
  have hd_gt_s : s < d := by exact_mod_cast hsd_lt
  have hd_ge3 : 3 ≤ d := by omega
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs_ge2)
  have hlog_ratio : R * Real.log (s : ℝ) < Real.log (d : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos (by exact_mod_cast hs_pos) R) hlt
    rwa [Real.log_rpow (by exact_mod_cast hs_pos)] at h1
  have hlim_gt : 2 - 1 / R < 2 - Real.log (s : ℝ) / Real.log (d : ℝ) := by
    have h1 : Real.log (s : ℝ) / Real.log (d : ℝ) < 1 / R := by
      rw [div_lt_div_iff₀ hlogd_pos (by linarith), one_mul, mul_comm]
      exact hlog_ratio
    linarith
  let Bmax : ℕ := (S - S).sup (fun z => z.natAbs)
  let δ : ℝ := (2 - Real.log (s : ℝ) / Real.log (d : ℝ)) - (2 - 1 / R)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hds_gt1 : (1 : ℝ) < (d : ℝ) / (s : ℝ) := by
    rw [one_lt_div (by exact_mod_cast hs_pos)]; exact hsd_lt
  obtain ⟨m1, hm1⟩ : ∃ m : ℕ, ((2 * Bmax + 1 : ℕ) : ℝ) < (d : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / ((2 * Bmax + 2 : ℕ) : ℝ) by positivity)
      (show (1 : ℝ) / (d : ℝ) < 1 by rw [div_lt_one (by exact_mod_cast (by omega : 0 < d))]; exact_mod_cast (by omega : 1 < d))
    refine ⟨m, ?_⟩
    rw [one_div, inv_pow, inv_lt_comm₀ (pow_pos (by exact_mod_cast (by omega : 0 < d)) m) (by positivity)] at hm
    simp only [one_div, inv_inv] at hm
    push_cast at hm ⊢; linarith
  obtain ⟨m2, hm2⟩ : ∃ m : ℕ, (4 : ℝ) < ((d : ℝ) / (s : ℝ)) ^ m := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (s : ℝ) / (d : ℝ) < 1 by rw [div_lt_one (by exact_mod_cast (by omega : 0 < d))]; exact hsd_lt)
    refine ⟨m, ?_⟩
    have hinv : ((s : ℝ) / (d : ℝ)) ^ m = (((d : ℝ) / (s : ℝ)) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
    rw [hinv, one_div, inv_lt_inv₀ (pow_pos (by linarith) m) (by norm_num)] at hm
    exact hm
  let m3 : ℕ := Nat.ceil ((2 * Real.log 4) / (δ * Real.log (d : ℝ))) + 1
  let m : ℕ := max (max m1 m2) (max m3 1)
  have hm_pos : 1 ≤ m := (le_max_right m3 1).trans (le_max_right _ _)
  have hdm_gt_B : 2 * Bmax + 1 < d ^ m := by
    have : ((2 * Bmax + 1 : ℕ) : ℝ) < (d : ℝ) ^ m :=
      hm1.trans_le (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d))
        ((le_max_left m1 m2).trans (le_max_left _ _)))
    exact_mod_cast this
  have hdm_gt_4sm : 4 * s ^ m < d ^ m := by
    have h1 : (4 : ℝ) < ((d : ℝ) / (s : ℝ)) ^ m :=
      hm2.trans_le (pow_le_pow_right₀ hds_gt1.le ((le_max_right m1 m2).trans (le_max_left _ _)))
    rw [div_pow, lt_div_iff₀ (pow_pos (by exact_mod_cast hs_pos) m)] at h1
    exact_mod_cast h1
  obtain ⟨p, hp_prime, hdm_lt_p, hp_le_2dm⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (d ^ m) (pow_ne_zero m (by omega))
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  let Sm : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m => S
  let Dm : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m => (S - S)
  let Tset : Finset (Fin m → Fin p) := Finset.univ
  let hash : (Fin m → Fin p) → (Fin m → ℤ) → ℕ :=
    fun t x => ((∑ j : Fin m, (t j).val * x j) % (p : ℤ)).toNat
  have hhash_lt : ∀ t x, hash t x < p := by
    intro t x
    dsimp only [hash]
    have hnn : 0 ≤ (∑ j : Fin m, ((t j).val : ℤ) * x j) % (p : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne')
    have hlt : (∑ j : Fin m, ((t j).val : ℤ) * x j) % (p : ℤ) < (p : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
    omega
  have hcoll_pair : ∀ x ∈ Dm, ∀ y ∈ Dm, x ≠ y →
      (Tset.filter fun t => hash t x = hash t y).card ≤ p ^ (m - 1) := by
    intro x hx y hy hne
    have hex : ∃ j0 : Fin m, x j0 ≠ y j0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨j0, hj0⟩
    have hndvd : ¬ (p ∣ (x j0 - y j0).natAbs) := by
      have hxj : (x j0).natAbs ≤ Bmax :=
        Finset.le_sup (f := fun z : ℤ => z.natAbs) (Fintype.mem_piFinset.mp hx j0)
      have hyj : (y j0).natAbs ≤ Bmax :=
        Finset.le_sup (f := fun z : ℤ => z.natAbs) (Fintype.mem_piFinset.mp hy j0)
      have hdiff_ne : x j0 - y j0 ≠ 0 := sub_ne_zero.mpr hj0
      have hdiff_lt : (x j0 - y j0).natAbs < p := by
        have htri : (x j0 - y j0).natAbs ≤ (x j0).natAbs + (y j0).natAbs := by
          have := abs_sub (x j0) (y j0); omega
        omega
      intro hdvd_nat
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) hdvd_nat
      omega
    let proj : (Fin m → Fin p) → ({j : Fin m // j ≠ j0} → Fin p) := fun t j => t j.val
    have hinj : Set.InjOn proj ((Tset.filter fun t => hash t x = hash t y) : Set (Fin m → Fin p)) := by
      intro t1 ht1 t2 ht2 hpeq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht1)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht2)).2
      have hmod_eq : ∀ t, hash t x = hash t y →
          (p : ℤ) ∣ ∑ j : Fin m, ((t j).val : ℤ) * (x j - y j) := by
        intro t ht
        dsimp only [hash] at ht
        set Sx : ℤ := ∑ j : Fin m, ((t j).val : ℤ) * x j
        set Sy : ℤ := ∑ j : Fin m, ((t j).val : ℤ) * y j
        have hxnn := Int.emod_nonneg Sx (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)
        have hynn := Int.emod_nonneg Sy (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)
        have hem : Sx % (p : ℤ) = Sy % (p : ℤ) := by omega
        have hdvd : (p : ℤ) ∣ Sx - Sy := by
          refine ⟨Sx / (p : ℤ) - Sy / (p : ℤ), ?_⟩
          have hdx := Int.mul_ediv_add_emod Sx (p : ℤ)
          have hdy := Int.mul_ediv_add_emod Sy (p : ℤ)
          linarith
        have hrew : Sx - Sy = ∑ j : Fin m, ((t j).val : ℤ) * (x j - y j) := by
          dsimp only [Sx, Sy]
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        rwa [← hrew]
      have hd1 := hmod_eq t1 h1
      have hd2 := hmod_eq t2 h2
      have hdsub : (p : ℤ) ∣ (∑ j : Fin m, ((t1 j).val : ℤ) * (x j - y j)) -
          (∑ j : Fin m, ((t2 j).val : ℤ) * (x j - y j)) := dvd_sub hd1 hd2
      have honly : (∑ j : Fin m, ((t1 j).val : ℤ) * (x j - y j)) -
          (∑ j : Fin m, ((t2 j).val : ℤ) * (x j - y j)) =
          (((t1 j0).val : ℤ) - ((t2 j0).val : ℤ)) * (x j0 - y j0) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j0]
        · ring
        · intro j _ hjne
          have heqj : t1 j = t2 j := congrFun hpeq ⟨j, hjne⟩
          rw [heqj]; ring
        · intro habs; exact absurd (Finset.mem_univ j0) habs
      rw [honly] at hdsub
      have hdvd_nat : p ∣ ((((t1 j0).val : ℤ) - ((t2 j0).val : ℤ)) * (x j0 - y j0)).natAbs :=
        Int.natCast_dvd.mp hdsub
      rw [Int.natAbs_mul] at hdvd_nat
      have hdvd_t : p ∣ (((t1 j0).val : ℤ) - ((t2 j0).val : ℤ)).natAbs :=
        (hp_prime.dvd_mul.mp hdvd_nat).resolve_right hndvd
      have ht0_eq : t1 j0 = t2 j0 := by
        have hlt1 := (t1 j0).isLt; have hlt2 := (t2 j0).isLt
        have hlt_abs : (((t1 j0).val : ℤ) - ((t2 j0).val : ℤ)).natAbs < p := by omega
        have hzero : (((t1 j0).val : ℤ) - ((t2 j0).val : ℤ)).natAbs = 0 := by
          by_contra hnz
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd_t
          omega
        ext; omega
      funext j
      by_cases hj : j = j0
      · subst hj; exact ht0_eq
      · exact congrFun hpeq ⟨j, hj⟩
    calc (Tset.filter fun t => hash t x = hash t y).card
        = ((Tset.filter fun t => hash t x = hash t y).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({j : Fin m // j ≠ j0} → Fin p)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = p ^ (m - 1) := by
          simp [Fintype.card_pi, Fintype.card_subtype_compl, Fintype.card_fin]
  let energy : (Fin m → Fin p) → ℕ :=
    fun t => ((Dm ×ˢ Dm).filter fun xy => hash t xy.1 = hash t xy.2).card
  have hDm_card : Dm.card = d ^ m := by simp [Dm, d, Fintype.card_piFinset, Finset.prod_const]
  have hTset_card : Tset.card = p ^ m := by simp [Tset]
  have hsum_energy : ∑ t ∈ Tset, energy t < 2 * p ^ m * d ^ m := by
    have hswap : ∑ t ∈ Tset, energy t =
        ∑ xy ∈ Dm ×ˢ Dm, (Tset.filter fun t => hash t xy.1 = hash t xy.2).card := by
      simp only [energy, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hsplit : ∑ xy ∈ Dm ×ˢ Dm, (Tset.filter fun t => hash t xy.1 = hash t xy.2).card ≤
        ∑ xy ∈ Dm ×ˢ Dm, (if xy.1 = xy.2 then p ^ m else p ^ (m - 1)) := by
      refine Finset.sum_le_sum fun xy hxy => ?_
      rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      split_ifs with heq
      · exact (Finset.card_filter_le _ _).trans_eq hTset_card
      · exact hcoll_pair xy.1 hx xy.2 hy heq
    have hdiag : ∑ xy ∈ Dm ×ˢ Dm, (if xy.1 = xy.2 then p ^ m else p ^ (m - 1)) =
        Dm.card * p ^ m + (Dm.card * Dm.card - Dm.card) * p ^ (m - 1) := by
      have h1 : ∀ xy : (Fin m → ℤ) × (Fin m → ℤ),
          (if xy.1 = xy.2 then p ^ m else p ^ (m - 1)) =
            (if xy.1 = xy.2 then p ^ m else 0) + (if xy.1 ≠ xy.2 then p ^ (m - 1) else 0) := by
        intro xy; split_ifs <;> simp_all
      simp_rw [h1, Finset.sum_add_distrib]
      have hA : ∑ xy ∈ Dm ×ˢ Dm, (if xy.1 = xy.2 then p ^ m else 0) = Dm.card * p ^ m := by
        rw [Finset.sum_product]
        have : ∀ x ∈ Dm, ∑ y ∈ Dm, (if x = y then p ^ m else 0) = p ^ m := fun x hx => by
          rw [Finset.sum_ite_eq Dm x (fun _ => p ^ m)]; simp only [hx, ite_true]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      have hB : ∑ xy ∈ Dm ×ˢ Dm, (if xy.1 ≠ xy.2 then p ^ (m - 1) else 0) =
          (Dm.card * Dm.card - Dm.card) * p ^ (m - 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        have hcomp : ((Dm ×ˢ Dm).filter fun xy => xy.1 ≠ xy.2).card +
            ((Dm ×ˢ Dm).filter fun xy => xy.1 = xy.2).card = (Dm ×ˢ Dm).card := by
          have hun : ((Dm ×ˢ Dm).filter fun xy => xy.1 ≠ xy.2) ∪ ((Dm ×ˢ Dm).filter fun xy => xy.1 = xy.2) = Dm ×ˢ Dm := by
            ext xy; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hdj : Disjoint ((Dm ×ˢ Dm).filter fun xy => xy.1 ≠ xy.2) ((Dm ×ˢ Dm).filter fun xy => xy.1 = xy.2) := by
            rw [Finset.disjoint_left]; intro xy h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint hdj, hun]
        have hdiag_c : ((Dm ×ˢ Dm).filter fun xy => xy.1 = xy.2).card = Dm.card := by
          rw [Finset.card_filter, Finset.sum_product]
          have : ∀ x ∈ Dm, ∑ y ∈ Dm, (if x = y then 1 else 0) = 1 := fun x hx => by
            rw [Finset.sum_ite_eq Dm x (fun _ => 1)]; simp only [hx, ite_true]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.card_product, hdiag_c] at hcomp
        omega
      rw [hA, hB]
    have h2 := hsplit.trans_eq hdiag
    rw [hDm_card] at h2
    have hpm : p ^ m = p * p ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hstrict : (d ^ m * d ^ m - d ^ m) * p ^ (m - 1) < p ^ m * d ^ m := by
      have h1 : d ^ m * d ^ m - d ^ m < d ^ m * p := by
        have hdm_pos : 0 < d ^ m := pow_pos (by omega) m
        have : d ^ m * d ^ m < d ^ m * p := Nat.mul_lt_mul_of_pos_left hdm_lt_p hdm_pos
        omega
      calc (d ^ m * d ^ m - d ^ m) * p ^ (m - 1)
          < (d ^ m * p) * p ^ (m - 1) := Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp_pos _)
        _ = (p * p ^ (m - 1)) * d ^ m := by ring
        _ = p ^ m * d ^ m := by rw [← hpm]
    linarith
  have hTset_ne : Tset.Nonempty := ⟨fun _ => ⟨0, hp_pos⟩, Finset.mem_univ _⟩
  obtain ⟨tstar, _, htstar_min⟩ := Finset.exists_min_image Tset energy hTset_ne
  have henergy_lt : energy tstar < 2 * d ^ m := by
    by_contra hge
    push Not at hge
    have hsum_ge : 2 * p ^ m * d ^ m ≤ ∑ t ∈ Tset, energy t := by
      calc 2 * p ^ m * d ^ m = Tset.card * (2 * d ^ m) := by rw [hTset_card]; ring
        _ ≤ Tset.card * energy tstar := Nat.mul_le_mul_left _ hge
        _ = ∑ _t ∈ Tset, energy tstar := by simp
        _ ≤ ∑ t ∈ Tset, energy t := Finset.sum_le_sum fun t ht => htstar_min t ht
    omega
  let ImD : Finset ℕ := Dm.image (hash tstar)
  have hCS : (d ^ m) ^ 2 ≤ ImD.card * energy tstar := by
    rw [← hDm_card]
    exact cauchy_schwarz_image_card Dm (hash tstar)
  have hImD_gt : (d ^ m : ℝ) / 2 < (ImD.card : ℝ) := by
    have he_pos : (0 : ℝ) < (energy tstar : ℝ) := by
      have : 0 < energy tstar := by
        by_contra h0
        have : energy tstar = 0 := by omega
        rw [this, mul_zero] at hCS
        have : 0 < (d ^ m) ^ 2 := pow_pos (pow_pos (by omega) m) 2
        omega
      exact_mod_cast this
    have he_lt : (energy tstar : ℝ) < 2 * (d : ℝ) ^ m := by exact_mod_cast henergy_lt
    have hCS_r : ((d : ℝ) ^ m) ^ 2 ≤ (ImD.card : ℝ) * (energy tstar : ℝ) := by exact_mod_cast hCS
    have hlt2 : ((d : ℝ) ^ m) ^ 2 < (ImD.card : ℝ) * (2 * (d : ℝ) ^ m) := by
      have hIm_pos : (0 : ℝ) < (ImD.card : ℝ) := by
        by_contra h0
        have : (ImD.card : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) ImD.card]
        rw [this, zero_mul] at hCS_r
        have : (0 : ℝ) < ((d : ℝ) ^ m) ^ 2 := by positivity
        linarith
      exact hCS_r.trans_lt (mul_lt_mul_of_pos_left he_lt hIm_pos)
    have hdm_pos : (0 : ℝ) < (d : ℝ) ^ m := by positivity
    nlinarith
  let U : Finset ℤ := Sm.image fun x => (hash tstar x : ℤ)
  have hUne : U.Nonempty := by
    rcases hS with ⟨u, hu⟩
    exact ⟨(hash tstar (fun _ => u) : ℤ), Finset.mem_image.mpr
      ⟨fun _ => u, Fintype.mem_piFinset.mpr fun _ => hu, rfl⟩⟩
  have hUmem : ∀ u ∈ U, 0 ≤ u ∧ u ≤ (p - 1 : ℤ) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    have := hhash_lt tstar x
    omega
  have hU_sub_ge : ImD.card ≤ (U - U).card := by
    let modp : ℤ → ℕ := fun z => (z % (p : ℤ)).toNat
    have hsub : ImD ⊆ (U - U).image modp := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
      choose x hx y hy hxy using fun j => Finset.mem_sub.mp (Fintype.mem_piFinset.mp hz j)
      refine Finset.mem_image.mpr ⟨(hash tstar x : ℤ) - (hash tstar y : ℤ),
        Finset.sub_mem_sub (Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩)
          (Finset.mem_image.mpr ⟨y, Fintype.mem_piFinset.mpr hy, rfl⟩), ?_⟩
      dsimp only [modp, hash]
      have hlin : ∑ j : Fin m, ((tstar j).val : ℤ) * z j =
          (∑ j : Fin m, ((tstar j).val : ℤ) * x j) - (∑ j : Fin m, ((tstar j).val : ℤ) * y j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [← hxy j]; ring
      have hxnn := Int.emod_nonneg (∑ j : Fin m, ((tstar j).val : ℤ) * x j) (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)
      have hynn := Int.emod_nonneg (∑ j : Fin m, ((tstar j).val : ℤ) * y j) (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)
      have hmod : (((∑ j : Fin m, ((tstar j).val : ℤ) * x j) % (p : ℤ)).toNat : ℤ) -
          (((∑ j : Fin m, ((tstar j).val : ℤ) * y j) % (p : ℤ)).toNat : ℤ) ≡
          ∑ j : Fin m, ((tstar j).val : ℤ) * z j [ZMOD (p : ℤ)] := by
        rw [Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn, hlin]
        exact (Int.mod_modEq _ _).sub (Int.mod_modEq _ _)
      change (((((∑ j : Fin m, ((tstar j).val : ℤ) * x j) % (p : ℤ)).toNat : ℤ) -
          (((∑ j : Fin m, ((tstar j).val : ℤ) * y j) % (p : ℤ)).toNat : ℤ)) % (p : ℤ)).toNat =
          ((∑ j : Fin m, ((tstar j).val : ℤ) * z j) % (p : ℤ)).toNat
      rw [hmod]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hU_add_le : (U + U).card ≤ 2 * s ^ m := by
    let ImS : Finset ℕ := (Fintype.piFinset fun _ : Fin m => (S + S)).image (hash tstar)
    have hImS_le : ImS.card ≤ s ^ m :=
      Finset.card_image_le.trans_eq (by simp [s, Fintype.card_piFinset, Finset.prod_const])
    have hsub : U + U ⊆ (ImS.image fun r : ℕ => (r : ℤ)) ∪ (ImS.image fun r : ℕ => (r : ℤ) + (p : ℤ)) := by
      intro w hw
      rcases Finset.mem_add.mp hw with ⟨u1, hu1, u2, hu2, rfl⟩
      rcases Finset.mem_image.mp hu1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨y, hy, rfl⟩
      let r : ℕ := hash tstar (fun j => x j + y j)
      have hr_mem : r ∈ ImS := Finset.mem_image.mpr
        ⟨fun j => x j + y j, Fintype.mem_piFinset.mpr fun j =>
          Finset.add_mem_add (Fintype.mem_piFinset.mp hx j) (Fintype.mem_piFinset.mp hy j), rfl⟩
      have h1lt := hhash_lt tstar x; have h2lt := hhash_lt tstar y; have hrlt := hhash_lt tstar (fun j => x j + y j)
      have hlin : ∑ j : Fin m, ((tstar j).val : ℤ) * (x j + y j) =
          (∑ j : Fin m, ((tstar j).val : ℤ) * x j) + (∑ j : Fin m, ((tstar j).val : ℤ) * y j) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      have hxnn := Int.emod_nonneg (∑ j : Fin m, ((tstar j).val : ℤ) * x j) (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)
      have hynn := Int.emod_nonneg (∑ j : Fin m, ((tstar j).val : ℤ) * y j) (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)
      have hznn := Int.emod_nonneg (∑ j : Fin m, ((tstar j).val : ℤ) * (x j + y j)) (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)
      have hmod : ((hash tstar x : ℤ) + (hash tstar y : ℤ)) % (p : ℤ) = (r : ℤ) := by
        dsimp only [r, hash]
        rw [Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn, Int.toNat_of_nonneg hznn, hlin]
        exact (Int.mod_modEq _ _).add (Int.mod_modEq _ _)
      have hcases : (hash tstar x : ℤ) + (hash tstar y : ℤ) = (r : ℤ) ∨
          (hash tstar x : ℤ) + (hash tstar y : ℤ) = (r : ℤ) + (p : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod ((hash tstar x : ℤ) + (hash tstar y : ℤ)) (p : ℤ)
        rw [hmod] at hdiv
        set q0 := ((hash tstar x : ℤ) + (hash tstar y : ℤ)) / (p : ℤ)
        have : q0 = 0 ∨ q0 = 1 := by
          have h0 : 0 ≤ q0 := Int.ediv_nonneg (by omega) (by omega)
          have h2 : q0 < 2 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
          omega
        rcases this with h0 | h1
        · left; nlinarith only [hdiv, h0]
        · right; nlinarith only [hdiv, h1]
      rcases hcases with hc | hc
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr_mem, hc.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr_mem, hc.symm⟩)
    calc (U + U).card
        ≤ ((ImS.image fun r : ℕ => (r : ℤ)) ∪ (ImS.image fun r : ℕ => (r : ℤ) + (p : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (ImS.image fun r : ℕ => (r : ℤ)).card + (ImS.image fun r : ℕ => (r : ℤ) + (p : ℤ)).card :=
          Finset.card_union_le _ _
      _ ≤ ImS.card + ImS.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ s ^ m + s ^ m := Nat.add_le_add hImS_le hImS_le
      _ = 2 * s ^ m := by ring
  have hU_ds : (U + U).card < (U - U).card := by
    have h1 : ((U + U).card : ℝ) ≤ 2 * (s : ℝ) ^ m := by exact_mod_cast hU_add_le
    have h2 : (d : ℝ) ^ m / 2 < ((U - U).card : ℝ) := hImD_gt.trans_le (by exact_mod_cast hU_sub_ge)
    have h3 : 4 * (s : ℝ) ^ m < (d : ℝ) ^ m := by exact_mod_cast hdm_gt_4sm
    exact_mod_cast (by linarith only [h1, h2, h3] : ((U + U).card : ℝ) < ((U - U).card : ℝ))
  have hadm := ghr_baseQ_admissible (a := (p - 1 : ℤ)) (by omega) hUne hUmem hU_ds
  have hle_C3a : 1 + Real.log (((U - U).card : ℝ) / ((U + U).card : ℝ)) /
      Real.log ((2 * ((p : ℤ) - 1) + 1 : ℤ) : ℝ) ≤ C3a :=
    le_csSup bddAbove_GHRAdmissible hadm
  have hUadd_pos : (0 : ℝ) < ((U + U).card : ℝ) := by
    have : 0 < (U + U).card := Finset.card_pos.mpr (by
      rcases hUne with ⟨u, hu⟩; exact ⟨u + u, Finset.add_mem_add hu hu⟩)
    exact_mod_cast this
  have hratio_gt : (d : ℝ) ^ m / (4 * (s : ℝ) ^ m) < ((U - U).card : ℝ) / ((U + U).card : ℝ) := by
    have h1 : ((U + U).card : ℝ) ≤ 2 * (s : ℝ) ^ m := by exact_mod_cast hU_add_le
    have h2 : (d : ℝ) ^ m / 2 < ((U - U).card : ℝ) := hImD_gt.trans_le (by exact_mod_cast hU_sub_ge)
    have h4sm : (0 : ℝ) < 4 * (s : ℝ) ^ m := by positivity
    rw [div_lt_div_iff₀ h4sm hUadd_pos]
    nlinarith only [h1, h2, hUadd_pos, h4sm]
  have hq_lt : ((2 * ((p : ℤ) - 1) + 1 : ℤ) : ℝ) < 4 * (d : ℝ) ^ m := by
    have : 2 * ((p : ℤ) - 1) + 1 < 4 * (d : ℤ) ^ m := by
      have : (p : ℤ) ≤ 2 * (d : ℤ) ^ m := by exact_mod_cast hp_le_2dm
      omega
    exact_mod_cast this
  have hq_gt1 : (1 : ℝ) < ((2 * ((p : ℤ) - 1) + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) < 2 * ((p : ℤ) - 1) + 1)
  have hm_ge_m3 : (2 * Real.log 4) / (δ * Real.log (d : ℝ)) < (m : ℝ) := by
    have h1 : (2 * Real.log 4) / (δ * Real.log (d : ℝ)) < ((m3 : ℕ) : ℝ) := by
      dsimp only [m3]; push_cast
      have hc := Nat.le_ceil ((2 * Real.log 4) / (δ * Real.log (d : ℝ)))
      linarith only [hc]
    have h2 : (m3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast ((le_max_left m3 1).trans (le_max_right _ _))
    linarith only [h1, h2]
  have hfinal := c3a_log_margin_step (R := R) (d := d) (s := s) (m := m)
    (uRat := ((U - U).card : ℝ) / ((U + U).card : ℝ)) (qVal := ((2 * ((p : ℤ) - 1) + 1 : ℤ) : ℝ))
    hs_ge2 hd_ge3 hdm_gt_4sm hlim_gt hratio_gt hq_gt1 hq_lt hm_ge_m3
  exact hfinal.trans_le hle_C3a

end C3eDual

end
