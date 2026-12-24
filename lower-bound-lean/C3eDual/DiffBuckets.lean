module

public import C3eDual.Alphabet
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import C3eDual.ZSumBound

public section

namespace C3eDual

open scoped Pointwise BigOperators


theorem k1Inf_ge_natAbs (d : ℤ) : d.natAbs ≤ k1Inf d := by
  rw [k1Inf_def]
  split <;> omega

theorem k1Inf_neg (d : ℤ) : k1Inf (-d) = k1Inf d := by
  rw [k1Inf_def, k1Inf_def, Int.natAbs_neg]

theorem k1Inf_eq_natAbs_of_ge12 {d : ℤ} (hd : 12 ≤ d.natAbs) : k1Inf d = d.natAbs := by
  rw [k1Inf_def]
  split <;> omega

theorem k1Inf_le_nineteen_of_lt12 {d : ℤ} (hd : d.natAbs < 12) : k1Inf d ≤ 19 := by
  rw [k1Inf_def]
  split <;> omega

theorem k1Inf_add_71_le (d : ℤ) : k1Inf (d + 71) ≤ k1Inf d + 71 := by
  by_cases h : 12 ≤ (d + 71).natAbs
  · rw [k1Inf_eq_natAbs_of_ge12 h]
    have hge := k1Inf_ge_natAbs d
    omega
  · have h19 := k1Inf_le_nineteen_of_lt12 (d := d + 71) (by omega)
    have hge := k1Inf_ge_natAbs d
    omega

theorem k1Inf_sub_71_le (d : ℤ) : k1Inf (d - 71) ≤ k1Inf d + 71 := by
  by_cases h : 12 ≤ (d - 71).natAbs
  · rw [k1Inf_eq_natAbs_of_ge12 h]
    have hge := k1Inf_ge_natAbs d
    omega
  · have h19 := k1Inf_le_nineteen_of_lt12 (d := d - 71) (by omega)
    have hge := k1Inf_ge_natAbs d
    omega

def cDShiftCost (r : ℕ) (q k : ℤ) : ℕ :=
  paramW1 * k1Inf ((r : ℤ) + 72 * k) + paramW2 * k1Inf (q - 71 * k)

theorem cDShiftCost_def (r : ℕ) (q k : ℤ) :
    cDShiftCost r q k = paramW1 * k1Inf ((r : ℤ) + 72 * k) + paramW2 * k1Inf (q - 71 * k) := by rfl

def cDInf (r : ℕ) (q : ℤ) : ℕ :=
  min (min (cDShiftCost r q (-2)) (cDShiftCost r q (-1)))
      (min (cDShiftCost r q 0) (cDShiftCost r q 1))

theorem cDInf_def (r : ℕ) (q : ℤ) :
    cDInf r q = min (min (cDShiftCost r q (-2)) (cDShiftCost r q (-1)))
                    (min (cDShiftCost r q 0) (cDShiftCost r q 1)) := by rfl

private theorem cDShiftCost_step_pos {r : ℕ} {q k : ℤ} (hk : 2 ≤ k) :
    cDShiftCost r q (k - 1) ≤ cDShiftCost r q k := by
  rw [cDShiftCost_def, cDShiftCost_def]
  have h1 : 12 ≤ ((r : ℤ) + 72 * k).natAbs := by omega
  have h2 : 12 ≤ ((r : ℤ) + 72 * (k - 1)).natAbs := by omega
  rw [k1Inf_eq_natAbs_of_ge12 h1, k1Inf_eq_natAbs_of_ge12 h2]
  have hdiff : ((r : ℤ) + 72 * k).natAbs = ((r : ℤ) + 72 * (k - 1)).natAbs + 72 := by omega
  have hq : k1Inf (q - 71 * (k - 1)) ≤ k1Inf (q - 71 * k) + 71 := by
    have : q - 71 * (k - 1) = (q - 71 * k) + 71 := by ring
    rw [this]; exact k1Inf_add_71_le _
  have hws : paramB1 * paramW1 > paramA1 * paramW2 := weight_shift_pos
  rw [paramA1_def, paramB1_def] at hws
  rw [hdiff]
  nlinarith only [hq, hws]

private theorem cDShiftCost_step_neg {r : ℕ} (hr : r < 72) {q k : ℤ} (hk : k ≤ -3) :
    cDShiftCost r q (k + 1) ≤ cDShiftCost r q k := by
  rw [cDShiftCost_def, cDShiftCost_def]
  have h1 : 12 ≤ ((r : ℤ) + 72 * k).natAbs := by omega
  have h2 : 12 ≤ ((r : ℤ) + 72 * (k + 1)).natAbs := by omega
  rw [k1Inf_eq_natAbs_of_ge12 h1, k1Inf_eq_natAbs_of_ge12 h2]
  have hdiff : ((r : ℤ) + 72 * k).natAbs = ((r : ℤ) + 72 * (k + 1)).natAbs + 72 := by omega
  have hq : k1Inf (q - 71 * (k + 1)) ≤ k1Inf (q - 71 * k) + 71 := by
    have : q - 71 * (k + 1) = (q - 71 * k) - 71 := by ring
    rw [this]; exact k1Inf_sub_71_le _
  have hws : paramB1 * paramW1 > paramA1 * paramW2 := weight_shift_pos
  rw [paramA1_def, paramB1_def] at hws
  rw [hdiff]
  nlinarith only [hq, hws]

theorem cDInf_le_cDShiftCost {r : ℕ} (hr : r < 72) (q k : ℤ) :
    cDInf r q ≤ cDShiftCost r q k := by
  by_cases hge : 2 ≤ k
  · have hpos : ∀ n : ℕ, cDShiftCost r q 1 ≤ cDShiftCost r q (1 + (n : ℤ)) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hstep := cDShiftCost_step_pos (r := r) (q := q) (k := 1 + ((m + 1 : ℕ) : ℤ)) (by omega)
        have hrew : 1 + ((m + 1 : ℕ) : ℤ) - 1 = 1 + (m : ℤ) := by push_cast; ring
        rw [hrew] at hstep
        exact ih.trans hstep
    have h1 : cDShiftCost r q 1 ≤ cDShiftCost r q k := by
      have hk := hpos (k - 1).toNat
      have hrew : 1 + ((k - 1).toNat : ℤ) = k := by omega
      rwa [hrew] at hk
    rw [cDInf_def]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans h1
  · by_cases hle : k ≤ -3
    · have hneg : ∀ n : ℕ, cDShiftCost r q (-2) ≤ cDShiftCost r q (-2 - (n : ℤ)) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          have hstep := cDShiftCost_step_neg hr (q := q) (k := -2 - ((m + 1 : ℕ) : ℤ)) (by omega)
          have hrew : -2 - ((m + 1 : ℕ) : ℤ) + 1 = -2 - (m : ℤ) := by push_cast; ring
          rw [hrew] at hstep
          exact ih.trans hstep
      have hm2 : cDShiftCost r q (-2) ≤ cDShiftCost r q k := by
        have hk := hneg (-2 - k).toNat
        have hrew : -2 - ((-2 - k).toNat : ℤ) = k := by omega
        rwa [hrew] at hk
      rw [cDInf_def]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans hm2
    · have h4 : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rw [cDInf_def]
      rcases h4 with rfl | rfl | rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)

theorem cD1Nat_ge_cDInf {r : ℕ} (hr : r < 72) {q : ℤ}
    (hd : (paramA1 : ℤ) * r + (paramB1 : ℤ) * q ∈ M1 - M1) :
    cDInf r q ≤ cD1Nat ((paramA1 : ℤ) * r + (paramB1 : ℤ) * q) := by
  rcases cD1Nat_ge_k1Inf hd with ⟨d1, d2, _, _, heq, hle⟩
  rw [paramA1_def, paramB1_def] at heq
  let k : ℤ := (d1 - (r : ℤ)) - (q - d2)
  have hd1 : d1 = (r : ℤ) + 72 * k := by dsimp only [k]; omega
  have hd2 : d2 = q - 71 * k := by dsimp only [k]; omega
  have hinf := cDInf_le_cDShiftCost hr q k
  rw [cDShiftCost_def, ← hd1, ← hd2] at hinf
  exact hinf.trans hle

theorem d1_canonical_unique {r1 r2 : ℕ} (h1 : r1 < 72) (h2 : r2 < 72) {q1 q2 : ℤ}
    (heq : (paramA1 : ℤ) * r1 + (paramB1 : ℤ) * q1 = (paramA1 : ℤ) * r2 + (paramB1 : ℤ) * q2) :
    r1 = r2 ∧ q1 = q2 := by
  rw [paramA1_def, paramB1_def] at heq
  omega

theorem d1_canonical_decomp (d : ℤ) :
    ∃ r : ℕ, r < 72 ∧ ∃ q : ℤ, (paramA1 : ℤ) * r + (paramB1 : ℤ) * q = d := by
  let r : ℕ := ((-d) % 72).toNat
  have hr_nn : 0 ≤ (-d) % 72 := Int.emod_nonneg (-d) (by omega)
  have hr_lt : (-d) % 72 < 72 := Int.emod_lt_of_pos (-d) (by omega)
  have hr72 : r < 72 := by dsimp only [r]; omega
  have hr_int : (r : ℤ) = (-d) % 72 := Int.toNat_of_nonneg hr_nn
  let q : ℤ := (d - 71 * (r : ℤ)) / 72
  have hdvd : 72 ∣ d - 71 * (r : ℤ) := by
    refine ⟨-((-d) / 72) - (r : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (-d) 72
    omega
  refine ⟨r, hr72, q, ?_⟩
  rw [paramA1_def, paramB1_def]
  have hmul : 72 * q = d - 71 * (r : ℤ) := by
    dsimp only [q]
    exact Int.mul_ediv_cancel' hdvd
  omega

theorem d1_canonical_q_bounds {r : ℕ} (hr : r < 72) {q : ℤ}
    (hd : (paramA1 : ℤ) * r + (paramB1 : ℤ) * q ∈ M1 - M1) :
    -568 ≤ q ∧ q ≤ 497 := by
  rcases Finset.mem_sub.mp hd with ⟨a, ha, b, hb, hab⟩
  have h1 := M1_bounds ha
  have h2 := M1_bounds hb
  rw [paramA1_def, paramB1_def] at hab
  omega


def cDHiIntercept (r : ℕ) : ℤ :=
  min (min ((paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) + 142 * (paramW2 : ℤ))
           ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) + 71 * (paramW2 : ℤ)))
      (min (paramW1 * k1Inf (r : ℤ) : ℤ)
           ((paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) - 71 * (paramW2 : ℤ)))

theorem cDHiIntercept_def (r : ℕ) :
    cDHiIntercept r =
      min (min ((paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) + 142 * (paramW2 : ℤ))
               ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) + 71 * (paramW2 : ℤ)))
          (min (paramW1 * k1Inf (r : ℤ) : ℤ)
               ((paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) - 71 * (paramW2 : ℤ))) := by rfl

def cDLoIntercept (r : ℕ) : ℤ :=
  min (min ((paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * (paramW2 : ℤ))
           ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ)))
      (min (paramW1 * k1Inf (r : ℤ) : ℤ)
           ((paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) + 71 * (paramW2 : ℤ)))

theorem cDLoIntercept_def (r : ℕ) :
    cDLoIntercept r =
      min (min ((paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * (paramW2 : ℤ))
               ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ)))
          (min (paramW1 * k1Inf (r : ℤ) : ℤ)
               ((paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) + 71 * (paramW2 : ℤ))) := by rfl

theorem cDInf_eq_upper {r : ℕ} {q : ℤ} (hq : 155 ≤ q) :
    (cDInf r q : ℤ) = cDHiIntercept r + (paramW2 : ℤ) * q := by
  have hk_eq : ∀ k : ℤ, -2 ≤ k → k ≤ 1 →
      (cDShiftCost r q k : ℤ) =
        ((paramW1 * k1Inf ((r : ℤ) + 72 * k) : ℤ) - 71 * k * (paramW2 : ℤ)) + (paramW2 : ℤ) * q := by
    intro k hk1 hk2
    rw [cDShiftCost_def]
    have hq12 : 12 ≤ (q - 71 * k).natAbs := by omega
    rw [k1Inf_eq_natAbs_of_ge12 hq12]
    push_cast
    rw [abs_of_nonneg (by omega)]; ring
  rw [cDInf_def, cDHiIntercept_def]
  simp only [Nat.cast_min]
  rw [hk_eq (-2) (by omega) (by omega), hk_eq (-1) (by omega) (by omega),
      hk_eq 0 (by omega) (by omega), hk_eq 1 (by omega) (by omega)]
  simp only [min_add_add_right]
  have hm2 : (r : ℤ) + 72 * (-2) = (r : ℤ) - 144 := by ring
  have hm1 : (r : ℤ) + 72 * (-1) = (r : ℤ) - 72 := by ring
  have h0 : (r : ℤ) + 72 * 0 = (r : ℤ) := by ring
  have h1 : (r : ℤ) + 72 * 1 = (r : ℤ) + 72 := by ring
  rw [hm2, hm1, h0, h1]
  congr 1
  refine congrArg₂ min (congrArg₂ min (by ring) (by ring)) (congrArg₂ min (by ring) (by ring))

theorem cDInf_eq_lower {r : ℕ} {q : ℤ} (hq : q ≤ -155) :
    (cDInf r q : ℤ) = cDLoIntercept r - (paramW2 : ℤ) * q := by
  have hk_eq : ∀ k : ℤ, -2 ≤ k → k ≤ 1 →
      (cDShiftCost r q k : ℤ) =
        ((paramW1 * k1Inf ((r : ℤ) + 72 * k) : ℤ) + 71 * k * (paramW2 : ℤ)) - (paramW2 : ℤ) * q := by
    intro k hk1 hk2
    rw [cDShiftCost_def]
    have hq12 : 12 ≤ (q - 71 * k).natAbs := by omega
    rw [k1Inf_eq_natAbs_of_ge12 hq12]
    push_cast
    rw [abs_of_nonpos (by omega)]; ring
  rw [cDInf_def, cDLoIntercept_def]
  simp only [Nat.cast_min]
  rw [hk_eq (-2) (by omega) (by omega), hk_eq (-1) (by omega) (by omega),
      hk_eq 0 (by omega) (by omega), hk_eq 1 (by omega) (by omega)]
  have hsub : ∀ a b c : ℤ, min (a - c) (b - c) = min a b - c := fun a b c => by
    simp only [sub_eq_add_neg, min_add_add_right]
  simp only [hsub]
  have hm2 : (r : ℤ) + 72 * (-2) = (r : ℤ) - 144 := by ring
  have hm1 : (r : ℤ) + 72 * (-1) = (r : ℤ) - 72 := by ring
  have h0 : (r : ℤ) + 72 * 0 = (r : ℤ) := by ring
  have h1 : (r : ℤ) + 72 * 1 = (r : ℤ) + 72 := by ring
  rw [hm2, hm1, h0, h1]
  congr 1
  refine congrArg₂ min (congrArg₂ min (by ring) (by ring)) (congrArg₂ min (by ring) (by ring))


def bestD1K (r : ℕ) (q : ℤ) : ℤ :=
  let c0 := cDShiftCost r q 0
  let c1 := cDShiftCost r q 1
  let cm1 := cDShiftCost r q (-1)
  let cm2 := cDShiftCost r q (-2)
  let k_a : ℤ := if (q - 71).natAbs ≤ paramU ∧ c1 < c0 then 1 else 0
  let c_a := cDShiftCost r q k_a
  let k_b : ℤ := if (q + 71).natAbs ≤ paramU ∧ cm1 < c_a then -1 else k_a
  let c_b := cDShiftCost r q k_b
  if (q + 142).natAbs ≤ paramU ∧ cm2 < c_b then -2 else k_b

theorem bestD1K_def (r : ℕ) (q : ℤ) :
    bestD1K r q =
      let c0 := cDShiftCost r q 0
      let c1 := cDShiftCost r q 1
      let cm1 := cDShiftCost r q (-1)
      let cm2 := cDShiftCost r q (-2)
      let k_a : ℤ := if (q - 71).natAbs ≤ paramU ∧ c1 < c0 then 1 else 0
      let c_a := cDShiftCost r q k_a
      let k_b : ℤ := if (q + 71).natAbs ≤ paramU ∧ cm1 < c_a then -1 else k_a
      let c_b := cDShiftCost r q k_b
      if (q + 142).natAbs ≤ paramU ∧ cm2 < c_b then -2 else k_b := by rfl

theorem bestD1K_valid {r : ℕ} (hr : r < 72) {q : ℤ} (hq : q.natAbs ≤ paramU) :
    ((r : ℤ) + 72 * bestD1K r q).natAbs ≤ paramU ∧
    (q - 71 * bestD1K r q).natAbs ≤ paramU := by
  dsimp only [bestD1K]
  split_ifs with h1 h2 h3
  all_goals
    rw [paramU_def] at *
    omega

theorem cD1Nat_le_bestD1K {r : ℕ} (hr : r < 72) {q : ℤ} (hq : q.natAbs ≤ paramU) :
    (paramA1 : ℤ) * r + (paramB1 : ℤ) * q ∈ M1 - M1 ∧
    cD1Nat ((paramA1 : ℤ) * r + (paramB1 : ℤ) * q) ≤ cDShiftCost r q (bestD1K r q) := by
  have hv := bestD1K_valid hr hq
  have hle := cD1Nat_le_k1Inf hv.1 hv.2
  have heq : (paramA1 : ℤ) * ((r : ℤ) + 72 * bestD1K r q) + (paramB1 : ℤ) * (q - 71 * bestD1K r q) =
      (paramA1 : ℤ) * r + (paramB1 : ℤ) * q := by
    rw [paramA1_def, paramB1_def]; ring
  rw [heq] at hle
  exact ⟨hle.1, by rw [cDShiftCost_def]; exact hle.2⟩

theorem sum_pow_Ico_eq {x : ℝ} (hx : x ≠ 1) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, x ^ t = (x ^ a - x ^ b) / (1 - x) := by
  have h1 : ∑ t ∈ Finset.Ico a b, x ^ t = ∑ j ∈ Finset.range (b - a), x ^ (a + j) := by
    refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
    · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Ico] at ht1 ht2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Ico] at ht; congr 1; omega
  rw [h1]
  have h2 : ∑ j ∈ Finset.range (b - a), x ^ (a + j) = x ^ a * ∑ j ∈ Finset.range (b - a), x ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => pow_add x a j
  rw [h2]
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [eq_div_iff h1mx]
  have hgeom : (x - 1) * ∑ j ∈ Finset.range (b - a), x ^ j = x ^ (b - a) - 1 := mul_geom_sum x (b - a)
  have hpow : x ^ a * x ^ (b - a) = x ^ b := by rw [← pow_add, Nat.add_sub_of_le hab]
  calc (x ^ a * ∑ j ∈ Finset.range (b - a), x ^ j) * (1 - x)
      = -(x ^ a * ((x - 1) * ∑ j ∈ Finset.range (b - a), x ^ j)) := by ring
    _ = -(x ^ a * (x ^ (b - a) - 1)) := by rw [hgeom]
    _ = x ^ a - x ^ a * x ^ (b - a) := by ring
    _ = x ^ a - x ^ b := by rw [hpow]

theorem ZD1_lower_bound {βD : ℝ} (hβ : 0 < βD) :
    let x1 := Real.exp (-βD * (paramW1 : ℝ))
    let x2 := Real.exp (-βD * (paramW2 : ℝ))
    ∑ r ∈ range72,
      ((∑ q ∈ Finset.Icc (-154 : ℤ) 154,
          x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q)) +
        (if paramW1 * k1Inf (r : ℤ) ≤ paramW1 * k1Inf ((r : ℤ) + 72) - 71 * paramW2 then
          x1 ^ k1Inf (r : ℤ) * ((x2 ^ 155 - x2 ^ 251) / (1 - x2))
         else
          x1 ^ k1Inf ((r : ℤ) + 72) * ((x2 ^ 84 - x2 ^ 180) / (1 - x2))) +
        x1 ^ k1Inf ((r : ℤ) + 72) * ((x2 ^ 180 - x2 ^ 250) / (1 - x2)) +
        (if (paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * paramW2 ≤
              min ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * paramW2) (paramW1 * k1Inf (r : ℤ) : ℤ) then
          x1 ^ k1Inf ((r : ℤ) - 144) * ((x2 ^ 13 - x2 ^ 109) / (1 - x2))
         else if (paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * paramW2 ≤ (paramW1 * k1Inf (r : ℤ) : ℤ) then
          x1 ^ k1Inf ((r : ℤ) - 72) * ((x2 ^ 84 - x2 ^ 180) / (1 - x2))
         else
          x1 ^ k1Inf (r : ℤ) * ((x2 ^ 155 - x2 ^ 251) / (1 - x2))) +
        x1 ^ k1Inf ((r : ℤ) - 144) * ((x2 ^ 109 - x2 ^ 251) / (1 - x2))) ≤ ZD1 βD := by
  intro x1 x2
  have hx2_lt1 : x2 < 1 := by
    dsimp only [x2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith
  have hx2_ne1 : x2 ≠ 1 := ne_of_lt hx2_lt1
  have hwt_eq : ∀ (a b : ℕ), x1 ^ a * x2 ^ b = Real.exp (-βD * ((paramW1 * a + paramW2 * b : ℕ) : ℝ)) := by
    intro a b; dsimp only [x1, x2]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hle_pt : ∀ (r : ℕ) (q k : ℤ),
      ((r : ℤ) + 72 * k).natAbs ≤ paramU → (q - 71 * k).natAbs ≤ paramU →
      x1 ^ k1Inf ((r : ℤ) + 72 * k) * x2 ^ k1Inf (q - 71 * k) ≤
        Real.exp (-βD * (cD1Nat ((paramA1 : ℤ) * r + (paramB1 : ℤ) * q) : ℝ)) := by
    intro r q k h1 h2
    have hc := cD1Nat_le_k1Inf h1 h2
    have heq : (paramA1 : ℤ) * ((r : ℤ) + 72 * k) + (paramB1 : ℤ) * (q - 71 * k) =
        (paramA1 : ℤ) * r + (paramB1 : ℤ) * q := by rw [paramA1_def, paramB1_def]; ring
    rw [heq] at hc
    rw [hwt_eq]
    apply Real.exp_le_exp.mpr
    have hr : (cD1Nat ((paramA1 : ℤ) * r + (paramB1 : ℤ) * q) : ℝ) ≤
        ((paramW1 * k1Inf ((r : ℤ) + 72 * k) + paramW2 * k1Inf (q - 71 * k) : ℕ) : ℝ) := by
      exact_mod_cast hc.2
    nlinarith only [hβ, hr]
  let Qall : Finset ℤ := Finset.Icc (-392 : ℤ) 320
  let emb : ℕ × ℤ → ℤ := fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2
  have hinj : Set.InjOn emb ((range72 ×ˢ Qall : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := mem_range72_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp1)).1
    have h2 := mem_range72_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp2)).1
    rcases d1_canonical_unique h1 h2 heq with ⟨hr, hq⟩
    exact Prod.ext hr hq
  have hsub : (range72 ×ˢ Qall).image emb ⊆ M1 - M1 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨r, q⟩, hp, rfl⟩
    have hr72 : r < 72 := mem_range72_iff.mp (Finset.mem_product.mp hp).1
    have hqI := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    dsimp only [emb]
    by_cases h1 : q ≤ -251
    · have hc := (cD1Nat_le_k1Inf (d1 := (r : ℤ) + 72 * (-2)) (d2 := q - 71 * (-2))
        (by rw [paramU_def]; omega) (by rw [paramU_def]; omega)).1
      have heq : (paramA1 : ℤ) * ((r : ℤ) + 72 * (-2)) + (paramB1 : ℤ) * (q - 71 * (-2)) =
          (paramA1 : ℤ) * r + (paramB1 : ℤ) * q := by rw [paramA1_def, paramB1_def]; ring
      rwa [heq] at hc
    · by_cases h2 : q ≤ 250
      · exact (cD1Nat_le_bestD1K hr72 (by rw [paramU_def]; omega)).1
      · have hc := (cD1Nat_le_k1Inf (d1 := (r : ℤ) + 72 * 1) (d2 := q - 71 * 1)
          (by rw [paramU_def]; omega) (by rw [paramU_def]; omega)).1
        have heq : (paramA1 : ℤ) * ((r : ℤ) + 72 * 1) + (paramB1 : ℤ) * (q - 71 * 1) =
            (paramA1 : ℤ) * r + (paramB1 : ℤ) * q := by rw [paramA1_def, paramB1_def]; ring
        rwa [heq] at hc
  have hZD_ge : ∑ r ∈ range72, ∑ q ∈ Qall,
      Real.exp (-βD * (cD1Nat ((paramA1 : ℤ) * r + (paramB1 : ℤ) * q) : ℝ)) ≤ ZD1 βD := by
    rw [ZD1_def, ← Finset.sum_product']
    calc ∑ p ∈ range72 ×ˢ Qall, Real.exp (-βD * (cD1Nat (emb p) : ℝ))
        = ∑ d ∈ (range72 ×ˢ Qall).image emb, Real.exp (-βD * (cD1Nat d : ℝ)) :=
          (Finset.sum_image (f := fun d : ℤ => Real.exp (-βD * (cD1Nat d : ℝ)))
            (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ d ∈ M1 - M1, Real.exp (-βD * (cD1Nat d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  refine le_trans ?_ hZD_ge
  refine Finset.sum_le_sum fun r hr => ?_
  have hr72 : r < 72 := mem_range72_iff.mp hr
  let Q1 : Finset ℤ := Finset.Icc (-392 : ℤ) (-251)
  let Q2 : Finset ℤ := Finset.Icc (-250 : ℤ) (-155)
  let Q3 : Finset ℤ := Finset.Icc (-154 : ℤ) 154
  let Q4 : Finset ℤ := Finset.Icc (155 : ℤ) 250
  let Q5 : Finset ℤ := Finset.Icc (251 : ℤ) 320
  let f : ℤ → ℝ := fun q => Real.exp (-βD * (cD1Nat ((paramA1 : ℤ) * r + (paramB1 : ℤ) * q) : ℝ))
  have hQsplit : ∑ q ∈ Qall, f q =
      (∑ q ∈ Q3, f q) + (∑ q ∈ Q4, f q) + (∑ q ∈ Q5, f q) + (∑ q ∈ Q2, f q) + (∑ q ∈ Q1, f q) := by
    have hdisj12 : Disjoint Q1 Q2 := by rw [Finset.disjoint_left]; intro q h1 h2; simp only [Q1, Q2, Finset.mem_Icc] at h1 h2; omega
    have hdisj123 : Disjoint (Q1 ∪ Q2) Q3 := by rw [Finset.disjoint_left]; intro q h1 h2; simp only [Q1, Q2, Q3, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
    have hdisj1234 : Disjoint (Q1 ∪ Q2 ∪ Q3) Q4 := by rw [Finset.disjoint_left]; intro q h1 h2; simp only [Q1, Q2, Q3, Q4, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
    have hdisj12345 : Disjoint (Q1 ∪ Q2 ∪ Q3 ∪ Q4) Q5 := by rw [Finset.disjoint_left]; intro q h1 h2; simp only [Q1, Q2, Q3, Q4, Q5, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
    have hunion : Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ Q5 = Qall := by
      ext q; simp only [Q1, Q2, Q3, Q4, Q5, Qall, Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj12345, Finset.sum_union hdisj1234,
        Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    ring
  rw [hQsplit]
  have hpos_tail : ∀ (k : ℤ) (q1 q2 s : ℕ),
      q1 ≤ q2 → s ≤ q1 → 12 ≤ q1 - s →
      ((r : ℤ) + 72 * k).natAbs ≤ paramU →
      (∀ q : ℤ, (q1 : ℤ) ≤ q → q ≤ (q2 : ℤ) → (q - 71 * k).natAbs ≤ paramU ∧ q - 71 * k = q - (s : ℤ)) →
      x1 ^ k1Inf ((r : ℤ) + 72 * k) * ((x2 ^ (q1 - s) - x2 ^ (q2 + 1 - s)) / (1 - x2)) ≤
        ∑ q ∈ Finset.Icc (q1 : ℤ) (q2 : ℤ), f q := by
    intro k q1 q2 s h12 hs h12s haU hvalid
    have hlow : ∀ q ∈ Finset.Icc (q1 : ℤ) (q2 : ℤ),
        x1 ^ k1Inf ((r : ℤ) + 72 * k) * x2 ^ (q - (s : ℤ)).toNat ≤ f q := by
      intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
      rcases hvalid q hq1 hq2 with ⟨hqu, hqs⟩
      have hk1 : k1Inf (q - 71 * k) = (q - (s : ℤ)).toNat := by
        rw [hqs, k1Inf_eq_natAbs_of_ge12 (by omega)]; omega
      rw [← hk1]; exact hle_pt r q k haU hqu
    refine le_trans ?_ (Finset.sum_le_sum hlow)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
    rw [← sum_pow_Ico_eq hx2_ne1 (by omega : q1 - s ≤ q2 + 1 - s)]
    refine le_of_eq (Finset.sum_bij (fun t _ => (t : ℤ) + (s : ℤ)) ?_ ?_ ?_ ?_)
    · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_Icc]; omega
    · intro t1 _ t2 _ heq; omega
    · intro q hq; rw [Finset.mem_Icc] at hq
      exact ⟨(q - (s : ℤ)).toNat, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro t _; exact congrArg (x2 ^ ·) (by omega)
  have hneg_tail : ∀ (k : ℤ) (p1 p2 s : ℕ),
      p1 ≤ p2 → s ≤ p1 → 12 ≤ p1 - s →
      ((r : ℤ) + 72 * k).natAbs ≤ paramU →
      (∀ q : ℤ, -(p2 : ℤ) ≤ q → q ≤ -(p1 : ℤ) → (q - 71 * k).natAbs ≤ paramU ∧ -(q - 71 * k) = -q - (s : ℤ)) →
      x1 ^ k1Inf ((r : ℤ) + 72 * k) * ((x2 ^ (p1 - s) - x2 ^ (p2 + 1 - s)) / (1 - x2)) ≤
        ∑ q ∈ Finset.Icc (-(p2 : ℤ)) (-(p1 : ℤ)), f q := by
    intro k p1 p2 s h12 hs h12s haU hvalid
    have hlow : ∀ q ∈ Finset.Icc (-(p2 : ℤ)) (-(p1 : ℤ)),
        x1 ^ k1Inf ((r : ℤ) + 72 * k) * x2 ^ (-q - (s : ℤ)).toNat ≤ f q := by
      intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
      rcases hvalid q hq1 hq2 with ⟨hqu, hqs⟩
      have hk1 : k1Inf (q - 71 * k) = (-q - (s : ℤ)).toNat := by
        rw [k1Inf_eq_natAbs_of_ge12 (by omega)]; omega
      rw [← hk1]; exact hle_pt r q k haU hqu
    refine le_trans ?_ (Finset.sum_le_sum hlow)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
    rw [← sum_pow_Ico_eq hx2_ne1 (by omega : p1 - s ≤ p2 + 1 - s)]
    refine le_of_eq (Finset.sum_bij (fun t _ => -((t : ℤ) + (s : ℤ))) ?_ ?_ ?_ ?_)
    · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_Icc]; omega
    · intro t1 _ t2 _ heq; omega
    · intro q hq; rw [Finset.mem_Icc] at hq
      exact ⟨(-q - (s : ℤ)).toNat, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro t _; exact congrArg (x2 ^ ·) (by omega)
  have hQ3 : ∑ q ∈ Q3, x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) ≤
      ∑ q ∈ Q3, f q := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hqI := Finset.mem_Icc.mp hq
    have hv := bestD1K_valid hr72 (q := q) (by rw [paramU_def]; omega)
    exact hle_pt r q (bestD1K r q) hv.1 hv.2
  have hQ4 : (if paramW1 * k1Inf (r : ℤ) ≤ paramW1 * k1Inf ((r : ℤ) + 72) - 71 * paramW2 then
        x1 ^ k1Inf (r : ℤ) * ((x2 ^ 155 - x2 ^ 251) / (1 - x2))
      else
        x1 ^ k1Inf ((r : ℤ) + 72) * ((x2 ^ 84 - x2 ^ 180) / (1 - x2))) ≤ ∑ q ∈ Q4, f q := by
    split_ifs
    · simpa using hpos_tail 0 155 250 0 (by omega) (by omega) (by omega) (by rw [paramU_def]; omega)
        (fun q h1 h2 => ⟨by rw [paramU_def]; omega, by ring⟩)
    · simpa using hpos_tail 1 155 250 71 (by omega) (by omega) (by omega) (by rw [paramU_def]; omega)
        (fun q h1 h2 => ⟨by rw [paramU_def]; omega, by ring⟩)
  have hQ5 : x1 ^ k1Inf ((r : ℤ) + 72) * ((x2 ^ 180 - x2 ^ 250) / (1 - x2)) ≤ ∑ q ∈ Q5, f q := by
    simpa using hpos_tail 1 251 320 71 (by omega) (by omega) (by omega) (by rw [paramU_def]; omega)
      (fun q h1 h2 => ⟨by rw [paramU_def]; omega, by ring⟩)
  have hQ2 : (if (paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * paramW2 ≤
          min ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * paramW2) (paramW1 * k1Inf (r : ℤ) : ℤ) then
        x1 ^ k1Inf ((r : ℤ) - 144) * ((x2 ^ 13 - x2 ^ 109) / (1 - x2))
      else if (paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * paramW2 ≤ (paramW1 * k1Inf (r : ℤ) : ℤ) then
        x1 ^ k1Inf ((r : ℤ) - 72) * ((x2 ^ 84 - x2 ^ 180) / (1 - x2))
      else
        x1 ^ k1Inf (r : ℤ) * ((x2 ^ 155 - x2 ^ 251) / (1 - x2))) ≤ ∑ q ∈ Q2, f q := by
    split_ifs
    · have h := hneg_tail (-2) 155 250 142 (by omega) (by omega) (by omega) (by rw [paramU_def]; omega)
        (fun q h1 h2 => ⟨by rw [paramU_def]; omega, by ring⟩)
      have hrw : (r : ℤ) + 72 * (-2) = (r : ℤ) - 144 := by ring
      rw [hrw] at h; exact h
    · have h := hneg_tail (-1) 155 250 71 (by omega) (by omega) (by omega) (by rw [paramU_def]; omega)
        (fun q h1 h2 => ⟨by rw [paramU_def]; omega, by ring⟩)
      have hrw : (r : ℤ) + 72 * (-1) = (r : ℤ) - 72 := by ring
      rw [hrw] at h; exact h
    · simpa using hneg_tail 0 155 250 0 (by omega) (by omega) (by omega) (by rw [paramU_def]; omega)
        (fun q h1 h2 => ⟨by rw [paramU_def]; omega, by ring⟩)
  have hQ1 : x1 ^ k1Inf ((r : ℤ) - 144) * ((x2 ^ 109 - x2 ^ 251) / (1 - x2)) ≤ ∑ q ∈ Q1, f q := by
    have h := hneg_tail (-2) 251 392 142 (by omega) (by omega) (by omega) (by rw [paramU_def]; omega)
      (fun q h1 h2 => ⟨by rw [paramU_def]; omega, by ring⟩)
    have hrw : (r : ℤ) + 72 * (-2) = (r : ℤ) - 144 := by ring
    rw [hrw] at h; exact h
  linarith only [hQ3, hQ4, hQ5, hQ2, hQ1]


theorem pairwise_min_bucket_bound {α : Type*} [DecidableEq α] {m : ℕ}
    (D : Fin m → Finset α) (a b : Fin m → α → ℝ)
    (ha_nn : ∀ j x, x ∈ D j → 0 ≤ a j x) (hb_nn : ∀ j x, x ∈ D j → 0 ≤ b j x)
    (bk : Fin m → α → ℤ) (Kset : Fin m → Finset ℤ)
    (hbk_mem : ∀ j x, x ∈ D j → bk j x ∈ Kset j)
    (A_ub B_ub : Fin m → ℤ → ℝ)
    (hA_ub : ∀ j k, k ∈ Kset j → ∑ x ∈ (D j).filter (fun x => bk j x = k), a j x ≤ A_ub j k)
    (hB_ub : ∀ j k, k ∈ Kset j → ∑ x ∈ (D j).filter (fun x => bk j x = k), b j x ≤ B_ub j k)
    (T : ℤ) :
    ∑ z ∈ Fintype.piFinset D, min (∏ j : Fin m, a j (z j)) (∏ j : Fin m, b j (z j)) ≤
      ∑ k ∈ Fintype.piFinset Kset,
        if T ≤ ∑ j : Fin m, k j then ∏ j : Fin m, A_ub j (k j) else ∏ j : Fin m, B_ub j (k j) := by
  let toB : (Fin m → α) → (Fin m → ℤ) := fun z j => bk j (z j)
  have hmaps : ∀ z ∈ Fintype.piFinset D, toB z ∈ Fintype.piFinset Kset := fun z hz =>
    Fintype.mem_piFinset.mpr fun j => hbk_mem j (z j) (Fintype.mem_piFinset.mp hz j)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun k hk => ?_
  have hfib_eq : (Fintype.piFinset D).filter (fun z => toB z = k) =
      Fintype.piFinset (fun j : Fin m => (D j).filter (fun x => bk j x = k j)) := by
    ext z
    simp only [Finset.mem_filter, Fintype.mem_piFinset, toB]
    constructor
    · rintro ⟨hz, heq⟩ j
      exact ⟨hz j, congrFun heq j⟩
    · intro h
      exact ⟨fun j => (h j).1, funext fun j => (h j).2⟩
  rw [hfib_eq]
  split_ifs with hT
  · calc ∑ z ∈ Fintype.piFinset (fun j => (D j).filter (fun x => bk j x = k j)),
          min (∏ j, a j (z j)) (∏ j, b j (z j))
        ≤ ∑ z ∈ Fintype.piFinset (fun j => (D j).filter (fun x => bk j x = k j)),
          ∏ j, a j (z j) := Finset.sum_le_sum fun z _ => min_le_left _ _
      _ = ∏ j : Fin m, ∑ x ∈ (D j).filter (fun x => bk j x = k j), a j x :=
          (Finset.prod_univ_sum (fun j => (D j).filter (fun x => bk j x = k j)) (fun j x => a j x)).symm
      _ ≤ ∏ j : Fin m, A_ub j (k j) := by
          refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun x hx =>
            ha_nn j x (Finset.mem_filter.mp hx).1) fun j _ =>
              hA_ub j (k j) (Fintype.mem_piFinset.mp hk j)
  · calc ∑ z ∈ Fintype.piFinset (fun j => (D j).filter (fun x => bk j x = k j)),
          min (∏ j, a j (z j)) (∏ j, b j (z j))
        ≤ ∑ z ∈ Fintype.piFinset (fun j => (D j).filter (fun x => bk j x = k j)),
          ∏ j, b j (z j) := Finset.sum_le_sum fun z _ => min_le_right _ _
      _ = ∏ j : Fin m, ∑ x ∈ (D j).filter (fun x => bk j x = k j), b j x :=
          (Finset.prod_univ_sum (fun j => (D j).filter (fun x => bk j x = k j)) (fun j x => b j x)).symm
      _ ≤ ∏ j : Fin m, B_ub j (k j) := by
          refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun x hx =>
            hb_nn j x (Finset.mem_filter.mp hx).1) fun j _ =>
              hB_ub j (k j) (Fintype.mem_piFinset.mp hk j)


@[expose] def shiftR2 (sr r : ℕ) : ℕ := (r + sr) % 72

@[expose] def shiftDQ (sr : ℕ) (sq : ℤ) (r : ℕ) : ℤ := sq + if 72 ≤ r + sr then 71 else 0

theorem shiftR2_def (sr r : ℕ) : shiftR2 sr r = (r + sr) % 72 := by rfl

theorem shiftDQ_def (sr : ℕ) (sq : ℤ) (r : ℕ) :
    shiftDQ sr sq r = sq + if 72 ≤ r + sr then 71 else 0 := by rfl

theorem shift_canonical_eq {sr r : ℕ} (hsr : sr < 72) (hr : r < 72) (sq q : ℤ) :
    ((paramA1 : ℤ) * r + (paramB1 : ℤ) * q) + ((paramA1 : ℤ) * sr + (paramB1 : ℤ) * sq) =
      (paramA1 : ℤ) * shiftR2 sr r + (paramB1 : ℤ) * (q + shiftDQ sr sq r) := by
  dsimp only [shiftR2, shiftDQ]
  rw [paramA1_def, paramB1_def]
  split_ifs with h
  · have hmod : (r + sr) % 72 = r + sr - 72 := by omega
    rw [hmod]; omega
  · have hmod : (r + sr) % 72 = r + sr := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega

theorem strip_bucket_upper_bound {βD : ℝ} (hβ : 0 < βD)
    (sr : ℕ) (hsr : sr < 72) (sq : ℤ) (s : ℤ) (hs_eq : (paramA1 : ℤ) * sr + (paramB1 : ℤ) * sq = s)
    (Qlo Qhi : ℤ) (hQhi1 : 155 ≤ Qhi) (hQhi2 : 155 ≤ Qhi + sq)
    (hQlo1 : 155 ≤ Qlo) (hQlo2 : 155 ≤ Qlo - sq - 71)
    (bw : ℤ) (_hbw : 0 < bw) (bkFlip wtShift : Bool) :
    let x2 := Real.exp (-βD * (paramW2 : ℝ))
    let bkOf : ℕ → ℤ → ℤ := fun r q =>
      let c1 : ℤ := (cDInf r q : ℤ)
      let c2 : ℤ := (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ)
      (if bkFlip then c2 - c1 else c1 - c2) / bw
    let bkHi : ℕ → ℤ := fun r =>
      let d_hi : ℤ := cDHiIntercept r - cDHiIntercept (shiftR2 sr r) - (paramW2 : ℤ) * shiftDQ sr sq r
      (if bkFlip then -d_hi else d_hi) / bw
    let bkLo : ℕ → ℤ := fun r =>
      let d_lo : ℤ := cDLoIntercept r - cDLoIntercept (shiftR2 sr r) + (paramW2 : ℤ) * shiftDQ sr sq r
      (if bkFlip then -d_lo else d_lo) / bw
    let Dshift : Finset ℤ := (M1 - M1).filter fun d => d + s ∈ M1 - M1
    let bkD : ℤ → ℤ := fun d =>
      let r : ℕ := ((-d) % 72).toNat
      let q : ℤ := (d - 71 * (r : ℤ)) / 72
      bkOf r q
    ∀ k : ℤ,
      (∑ d ∈ Dshift.filter (fun d => bkD d = k),
          Real.exp (-βD * (cD1Nat (if wtShift then d + s else d) : ℝ))) ≤
        ∑ r ∈ range72,
          ((∑ q ∈ (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q => bkOf r q = k),
              Real.exp (-βD * ((if wtShift then cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) else cDInf r q : ℕ) : ℝ))) +
           (if bkHi r = k then
              Real.exp (-βD * ((if wtShift then cDHiIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qhi + shiftDQ sr sq r)
                               else cDHiIntercept r + (paramW2 : ℤ) * Qhi : ℤ) : ℝ)) / (1 - x2)
            else 0) +
           (if bkLo r = k then
              Real.exp (-βD * ((if wtShift then cDLoIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qlo - shiftDQ sr sq r)
                               else cDLoIntercept r + (paramW2 : ℤ) * Qlo : ℤ) : ℝ)) / (1 - x2)
            else 0)) := by
  intro x2 bkOf bkHi bkLo Dshift bkD k
  have hx2_pos : 0 < x2 := Real.exp_pos _
  have hx2_lt1 : x2 < 1 := by
    dsimp only [x2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith
  have h1mx2 : 0 < 1 - x2 := by linarith
  let Qmax : ℤ := max 600 (max Qlo Qhi) + 1
  let toRQ : ℤ → ℕ × ℤ := fun d => (((-d) % 72).toNat, (d - 71 * (((-d) % 72).toNat : ℤ)) / 72)
  have htoRQ_spec : ∀ d : ℤ, (toRQ d).1 < 72 ∧ (paramA1 : ℤ) * (toRQ d).1 + (paramB1 : ℤ) * (toRQ d).2 = d := by
    intro d
    rcases d1_canonical_decomp d with ⟨r, hr, q, hreq⟩
    have hr_nn : 0 ≤ (-d) % 72 := Int.emod_nonneg (-d) (by omega)
    have hr_lt : (-d) % 72 < 72 := Int.emod_lt_of_pos (-d) (by omega)
    have hr' : (toRQ d).1 < 72 := by dsimp only [toRQ]; omega
    have hdiv := Int.mul_ediv_add_emod (-d) 72
    have hdvd : 72 ∣ d - 71 * ((toRQ d).1 : ℤ) := by
      refine ⟨-((-d) / 72) - ((toRQ d).1 : ℤ), ?_⟩
      dsimp only [toRQ]; omega
    refine ⟨hr', ?_⟩
    rw [paramA1_def, paramB1_def]
    have hmul : 72 * (toRQ d).2 = d - 71 * ((toRQ d).1 : ℤ) := Int.mul_ediv_cancel' hdvd
    omega
  have hinj : Set.InjOn toRQ ((Dshift.filter fun d => bkD d = k : Finset ℤ) : Set ℤ) := by
    intro d1 _ d2 _ heq
    have h1 := (htoRQ_spec d1).2
    have h2 := (htoRQ_spec d2).2
    rw [heq] at h1; linarith
  have hcost_pt : ∀ d ∈ Dshift,
      Real.exp (-βD * (cD1Nat (if wtShift then d + s else d) : ℝ)) ≤
        Real.exp (-βD * ((if wtShift then cDInf (shiftR2 sr (toRQ d).1) ((toRQ d).2 + shiftDQ sr sq (toRQ d).1)
                          else cDInf (toRQ d).1 (toRQ d).2 : ℕ) : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdM, hdsM⟩
    rcases htoRQ_spec d with ⟨hr72, hdeq⟩
    apply Real.exp_le_exp.mpr
    have hnat : (if wtShift then cDInf (shiftR2 sr (toRQ d).1) ((toRQ d).2 + shiftDQ sr sq (toRQ d).1)
                 else cDInf (toRQ d).1 (toRQ d).2) ≤ cD1Nat (if wtShift then d + s else d) := by
      cases wtShift
      · simp only [Bool.false_eq_true, ite_false]
        have h1 := cD1Nat_ge_cDInf hr72 (hdeq.symm ▸ hdM)
        rwa [hdeq] at h1
      · simp only [ite_true]
        have hshift := shift_canonical_eq hsr hr72 sq (toRQ d).2
        rw [hdeq, hs_eq] at hshift
        have hlt : shiftR2 sr (toRQ d).1 < 72 := Nat.mod_lt _ (by omega)
        have h1 := cD1Nat_ge_cDInf hlt (hshift ▸ hdsM)
        rwa [← hshift] at h1
    have hr : ((if wtShift then cDInf (shiftR2 sr (toRQ d).1) ((toRQ d).2 + shiftDQ sr sq (toRQ d).1)
                else cDInf (toRQ d).1 (toRQ d).2 : ℕ) : ℝ) ≤
              (cD1Nat (if wtShift then d + s else d) : ℝ) := by exact_mod_cast hnat
    nlinarith only [hβ, hr]
  let Qbox : Finset ℤ := Finset.Icc (-Qmax) Qmax
  let g : ℕ → ℤ → ℝ := fun r q =>
    if bkOf r q = k then
      Real.exp (-βD * ((if wtShift then cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) else cDInf r q : ℕ) : ℝ))
    else 0
  have hsub : (Dshift.filter fun d => bkD d = k).image toRQ ⊆ range72 ×ˢ Qbox := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    have hdM := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    rcases htoRQ_spec d with ⟨hr72, hdeq⟩
    rw [← hdeq] at hdM
    have hqb := d1_canonical_q_bounds hr72 hdM
    exact Finset.mem_product.mpr ⟨mem_range72_iff.mpr hr72, Finset.mem_Icc.mpr (by dsimp only [Qmax]; omega)⟩
  have hstep1 : ∑ d ∈ Dshift.filter (fun d => bkD d = k),
        Real.exp (-βD * (cD1Nat (if wtShift then d + s else d) : ℝ)) ≤
      ∑ r ∈ range72, ∑ q ∈ Qbox, g r q := by
    calc ∑ d ∈ Dshift.filter (fun d => bkD d = k),
            Real.exp (-βD * (cD1Nat (if wtShift then d + s else d) : ℝ))
        ≤ ∑ d ∈ Dshift.filter (fun d => bkD d = k), g (toRQ d).1 (toRQ d).2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_filter.mp hd with ⟨hdS, hbk⟩
          have hbk' : bkOf (toRQ d).1 (toRQ d).2 = k := hbk
          dsimp only [g]; simp only [hbk', ite_true]
          exact hcost_pt d hdS
      _ = ∑ p ∈ (Dshift.filter fun d => bkD d = k).image toRQ, g p.1 p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℤ => g p.1 p.2) (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ p ∈ range72 ×ˢ Qbox, g p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by dsimp only [g]; split_ifs <;> positivity
      _ = ∑ r ∈ range72, ∑ q ∈ Qbox, g r q := Finset.sum_product _ _ _
  refine hstep1.trans (Finset.sum_le_sum fun r hr => ?_)
  have hr72 : r < 72 := mem_range72_iff.mp hr
  let Qmid : Finset ℤ := Finset.Icc (-Qlo + 1) (Qhi - 1)
  let Qtop : Finset ℤ := Finset.Icc Qhi Qmax
  let Qbot : Finset ℤ := Finset.Icc (-Qmax) (-Qlo)
  have hQsplit : ∑ q ∈ Qbox, g r q = (∑ q ∈ Qmid, g r q) + (∑ q ∈ Qtop, g r q) + (∑ q ∈ Qbot, g r q) := by
    have hd1 : Disjoint Qbot Qmid := by
      rw [Finset.disjoint_left]; intro q h1 h2; simp only [Qbot, Qmid, Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Qbot ∪ Qmid) Qtop := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Qbot, Qmid, Qtop, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
    have hu : Qbot ∪ Qmid ∪ Qtop = Qbox := by
      ext q; simp only [Qbot, Qmid, Qtop]; simp only [Qbox, Finset.mem_union, Finset.mem_Icc]; dsimp only [Qmax]; omega
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]; ring
  rw [hQsplit]
  have hmid_eq : ∑ q ∈ Qmid, g r q =
      ∑ q ∈ Qmid.filter (fun q => bkOf r q = k),
        Real.exp (-βD * ((if wtShift then cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) else cDInf r q : ℕ) : ℝ)) := by
    rw [Finset.sum_filter]
  have htop_le : ∑ q ∈ Qtop, g r q ≤
      if bkHi r = k then
        Real.exp (-βD * ((if wtShift then cDHiIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qhi + shiftDQ sr sq r)
                         else cDHiIntercept r + (paramW2 : ℤ) * Qhi : ℤ) : ℝ)) / (1 - x2)
      else 0 := by
    have hbk_top : ∀ q ∈ Qtop, bkOf r q = bkHi r := by
      intro q hq
      have hqhi : Qhi ≤ q := (Finset.mem_Icc.mp hq).1
      have hdq_ge : sq ≤ shiftDQ sr sq r := by dsimp only [shiftDQ]; split_ifs <;> omega
      dsimp only [bkOf, bkHi]
      rw [cDInf_eq_upper (by omega : 155 ≤ q), cDInf_eq_upper (by omega : 155 ≤ q + shiftDQ sr sq r)]
      cases bkFlip <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> ring
    by_cases hbk : bkHi r = k
    · simp only [hbk, ite_true]
      let c0 : ℤ := if wtShift then cDHiIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qhi + shiftDQ sr sq r)
                    else cDHiIntercept r + (paramW2 : ℤ) * Qhi
      have hterm : ∀ q ∈ Qtop, g r q = Real.exp (-βD * (c0 : ℝ)) * x2 ^ (q - Qhi).toNat := by
        intro q hq
        have hqhi : Qhi ≤ q := (Finset.mem_Icc.mp hq).1
        have hdq_ge : sq ≤ shiftDQ sr sq r := by dsimp only [shiftDQ]; split_ifs <;> omega
        have h1 : bkOf r q = k := (hbk_top q hq).trans hbk
        dsimp only [g]; simp only [h1, ite_true]
        dsimp only [x2]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hqdiff : ((q - Qhi).toNat : ℤ) = q - Qhi := by omega
        have hc_eq : ((if wtShift then cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) else cDInf r q : ℕ) : ℤ) =
            c0 + (paramW2 : ℤ) * ((q - Qhi).toNat : ℤ) := by
          dsimp only [c0]
          cases wtShift
          · simp only [Bool.false_eq_true, ite_false]
            rw [cDInf_eq_upper (by omega : 155 ≤ q), hqdiff]; ring
          · simp only [ite_true]
            rw [cDInf_eq_upper (by omega : 155 ≤ q + shiftDQ sr sq r), hqdiff]; ring
        have hc_r : ((if wtShift then cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) else cDInf r q : ℕ) : ℝ) =
            (c0 : ℝ) + (paramW2 : ℝ) * ((q - Qhi).toNat : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hc_eq
          cases wtShift <;> (simp only [Bool.false_eq_true, ite_false, ite_true] at this ⊢; push_cast at this ⊢; exact this)
        rw [hc_r]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hbij : ∑ q ∈ Qtop, x2 ^ (q - Qhi).toNat = ∑ j ∈ Finset.range (Qmax - Qhi + 1).toNat, x2 ^ j := by
        refine Finset.sum_bij (fun q _ => (q - Qhi).toNat) ?_ ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; dsimp only [Qmax] at hq ⊢; omega
        · intro q1 hq1 q2 hq2 heq; rw [Finset.mem_Icc] at hq1 hq2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨Qhi + j, Finset.mem_Icc.mpr (by dsimp only [Qmax] at hj ⊢; omega), by omega⟩
        · intro q _; rfl
      rw [hbij]
      rw [← one_div, le_div_iff₀ h1mx2]
      have hgeom : (x2 - 1) * ∑ j ∈ Finset.range (Qmax - Qhi + 1).toNat, x2 ^ j =
          x2 ^ (Qmax - Qhi + 1).toNat - 1 := mul_geom_sum x2 _
      have hpow : 0 ≤ x2 ^ (Qmax - Qhi + 1).toNat := pow_nonneg hx2_pos.le _
      linarith only [hgeom, hpow]
    · simp only [hbk, ite_false]
      have hzero : ∀ q ∈ Qtop, g r q = 0 := fun q hq => by
        dsimp only [g]; rw [hbk_top q hq]; simp only [hbk, ite_false]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
  have hbot_le : ∑ q ∈ Qbot, g r q ≤
      if bkLo r = k then
        Real.exp (-βD * ((if wtShift then cDLoIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qlo - shiftDQ sr sq r)
                         else cDLoIntercept r + (paramW2 : ℤ) * Qlo : ℤ) : ℝ)) / (1 - x2)
      else 0 := by
    have hbk_bot : ∀ q ∈ Qbot, bkOf r q = bkLo r := by
      intro q hq
      have hqlo : q ≤ -Qlo := (Finset.mem_Icc.mp hq).2
      have hdq_le : shiftDQ sr sq r ≤ sq + 71 := by dsimp only [shiftDQ]; split_ifs <;> omega
      dsimp only [bkOf, bkLo]
      rw [cDInf_eq_lower (by omega : q ≤ -155), cDInf_eq_lower (by omega : q + shiftDQ sr sq r ≤ -155)]
      cases bkFlip <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> ring
    by_cases hbk : bkLo r = k
    · simp only [hbk, ite_true]
      let c0 : ℤ := if wtShift then cDLoIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qlo - shiftDQ sr sq r)
                    else cDLoIntercept r + (paramW2 : ℤ) * Qlo
      have hterm : ∀ q ∈ Qbot, g r q = Real.exp (-βD * (c0 : ℝ)) * x2 ^ (-Qlo - q).toNat := by
        intro q hq
        have hqlo : q ≤ -Qlo := (Finset.mem_Icc.mp hq).2
        have hdq_le : shiftDQ sr sq r ≤ sq + 71 := by dsimp only [shiftDQ]; split_ifs <;> omega
        have h1 : bkOf r q = k := (hbk_bot q hq).trans hbk
        dsimp only [g]; simp only [h1, ite_true]
        dsimp only [x2]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hqdiff : ((-Qlo - q).toNat : ℤ) = -Qlo - q := by omega
        have hc_eq : ((if wtShift then cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) else cDInf r q : ℕ) : ℤ) =
            c0 + (paramW2 : ℤ) * ((-Qlo - q).toNat : ℤ) := by
          dsimp only [c0]
          cases wtShift
          · simp only [Bool.false_eq_true, ite_false]
            rw [cDInf_eq_lower (by omega : q ≤ -155), hqdiff]; ring
          · simp only [ite_true]
            rw [cDInf_eq_lower (by omega : q + shiftDQ sr sq r ≤ -155), hqdiff]; ring
        have hc_r : ((if wtShift then cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) else cDInf r q : ℕ) : ℝ) =
            (c0 : ℝ) + (paramW2 : ℝ) * ((-Qlo - q).toNat : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hc_eq
          cases wtShift <;> (simp only [Bool.false_eq_true, ite_false, ite_true] at this ⊢; push_cast at this ⊢; exact this)
        rw [hc_r]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hbij : ∑ q ∈ Qbot, x2 ^ (-Qlo - q).toNat = ∑ j ∈ Finset.range (Qmax - Qlo + 1).toNat, x2 ^ j := by
        refine Finset.sum_bij (fun q _ => (-Qlo - q).toNat) ?_ ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; dsimp only [Qmax] at hq ⊢; omega
        · intro q1 hq1 q2 hq2 heq; rw [Finset.mem_Icc] at hq1 hq2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨-Qlo - j, Finset.mem_Icc.mpr (by dsimp only [Qmax] at hj ⊢; omega), by omega⟩
        · intro q _; rfl
      rw [hbij]
      rw [← one_div, le_div_iff₀ h1mx2]
      have hgeom : (x2 - 1) * ∑ j ∈ Finset.range (Qmax - Qlo + 1).toNat, x2 ^ j =
          x2 ^ (Qmax - Qlo + 1).toNat - 1 := mul_geom_sum x2 _
      have hpow : 0 ≤ x2 ^ (Qmax - Qlo + 1).toNat := pow_nonneg hx2_pos.le _
      linarith only [hgeom, hpow]
    · simp only [hbk, ite_false]
      have hzero : ∀ q ∈ Qbot, g r q = 0 := fun q hq => by
        dsimp only [g]; rw [hbk_bot q hq]; simp only [hbk, ite_false]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
  linarith only [hmid_eq, htop_le, hbot_le]

end C3eDual

end
