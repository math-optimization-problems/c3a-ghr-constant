module

public import C3eDual.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import C3eDual.FreimanLattice

public section

namespace C3eDual

theorem isGap_false_of_ge_twelve {n : ℕ} (hn : 12 ≤ n) : isGap n = false := by
  rw [isGap_def]
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

theorem isGap_add_false {a b : ℕ} (ha : isGap a = false) (hb : isGap b = false) :
    isGap (a + b) = false := by
  by_cases h12 : 12 ≤ a + b
  · exact isGap_false_of_ge_twelve h12
  · have ha12 : a < 12 := by omega
    have hb12 : b < 12 := by omega
    rw [isGap_def] at ha hb ⊢
    revert ha hb
    generalize a = x at ha12 h12
    generalize b = y at hb12 h12
    interval_cases x <;> interval_cases y <;> decide

def s1Star (r : ℕ) : ℕ :=
  if isGap r then r + 72 else r

theorem s1Star_def (r : ℕ) : s1Star r = if isGap r then r + 72 else r := by rfl

theorem isGap_s1Star_false {r : ℕ} (hr : r < 72) : isGap (s1Star r) = false := by
  rw [s1Star_def]
  split_ifs with h
  · exact isGap_false_of_ge_twelve (by omega)
  · exact Bool.eq_false_iff.mpr h

theorem weight_shift_pos : paramB1 * paramW1 > paramA1 * paramW2 := by
  rw [paramA1_def, paramB1_def, paramW1_def, paramW2_def]
  decide

theorem s1_canonical_lower_bound {s1 s2 : ℕ}
    (hs1 : isGap s1 = false) (hs2 : isGap s2 = false) :
    let r := s1 % 72
    ∃ q : ℕ, isGap q = false ∧
      paramA1 * s1Star r + paramB1 * q = paramA1 * s1 + paramB1 * s2 ∧
      paramW1 * s1Star r + paramW2 * q ≤ paramW1 * s1 + paramW2 * s2 := by
  intro r
  let k := s1 / 72
  have hdiv : s1 = 72 * k + r := (Nat.div_add_mod s1 72).symm
  have hr72 : r < 72 := Nat.mod_lt s1 (by omega)
  by_cases hgap : isGap r = true
  · have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero, zero_add] at hdiv
      rw [← hdiv, hs1] at hgap
      exact Bool.false_ne_true hgap
    refine ⟨s2 + 71 * (k - 1), ?_, ?_, ?_⟩
    · by_cases hk_eq : k = 1
      · simp [hk_eq, hs2]
      · exact isGap_false_of_ge_twelve (by omega)
    · rw [s1Star_def, paramA1_def, paramB1_def]
      simp only [hgap, ite_true]
      omega
    · rw [s1Star_def]
      simp only [hgap, ite_true]
      have hws : paramB1 * paramW1 > paramA1 * paramW2 := weight_shift_pos
      rw [paramA1_def, paramB1_def] at hws
      have hk_eq : s1 = (r + 72) + 72 * (k - 1) := by omega
      rw [hk_eq]
      nlinarith
  · have hgap_f : isGap r = false := Bool.eq_false_iff.mpr hgap
    refine ⟨s2 + 71 * k, ?_, ?_, ?_⟩
    · by_cases hk0 : k = 0
      · simp [hk0, hs2]
      · exact isGap_false_of_ge_twelve (by omega)
    · rw [s1Star_def, paramA1_def, paramB1_def]
      simp only [hgap_f, Bool.false_eq_true, ite_false]
      omega
    · rw [s1Star_def]
      simp only [hgap_f, Bool.false_eq_true, ite_false]
      have hws : paramB1 * paramW1 > paramA1 * paramW2 := weight_shift_pos
      rw [paramA1_def, paramB1_def] at hws
      rw [hdiv]
      nlinarith

theorem s1_canonical_unique {r1 r2 q1 q2 : ℕ} (hr1 : r1 < 72) (hr2 : r2 < 72)
    (heq : paramA1 * s1Star r1 + paramB1 * q1 = paramA1 * s1Star r2 + paramB1 * q2) :
    r1 = r2 ∧ q1 = q2 := by
  have hmod1 : (paramA1 * s1Star r1 + paramB1 * q1) % 72 = (71 * r1) % 72 := by
    rw [s1Star_def, paramA1_def, paramB1_def]
    split_ifs <;> omega
  have hmod2 : (paramA1 * s1Star r2 + paramB1 * q2) % 72 = (71 * r2) % 72 := by
    rw [s1Star_def, paramA1_def, paramB1_def]
    split_ifs <;> omega
  have h71 : (71 * r1) % 72 = (71 * r2) % 72 := by
    rw [← hmod1, ← hmod2, heq]
  have hr_eq : r1 = r2 := by omega
  subst hr_eq
  rw [paramA1_def, paramB1_def] at heq
  exact ⟨rfl, by omega⟩

theorem dS2_cost_strict_drop : 35 * paramW1 + 162 * paramW2 < 197 * paramW2 := by
  rw [paramW1_def, paramW2_def]; decide

theorem paramB_eq : paramB = 197 * paramB1 := by rw [paramB_def, paramB1_def]
theorem paramA_eq : paramA = 35 * paramA1 + 162 * paramB1 := by rw [paramA_def, paramA1_def, paramB1_def]

private def isGapRaw (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 3 || n == 6 || n == 7 || n == 11

private def k1InfRaw (a : ℕ) : ℕ :=
  match a with
  | 1 => 9 | 2 => 18 | 3 => 13 | 6 => 14 | 7 => 17 | 11 => 19 | x => x

private theorem k1Inf_le_add_small :
    ∀ a b : Fin 20, isGapRaw a.val = false → isGapRaw b.val = false →
      k1InfRaw ((a.val : ℤ) - (b.val : ℤ)).natAbs ≤ a.val + b.val := by
  decide

theorem k1Inf_le_add {a b : ℕ} (ha : isGap a = false) (hb : isGap b = false) :
    k1Inf ((a : ℤ) - (b : ℤ)) ≤ a + b := by
  rw [k1Inf_def]
  by_cases h20 : 20 ≤ a + b
  · split <;> omega
  · have ha' : isGapRaw a = false := by rw [isGap_def] at ha; exact ha
    have hb' : isGapRaw b = false := by rw [isGap_def] at hb; exact hb
    exact k1Inf_le_add_small ⟨a, by omega⟩ ⟨b, by omega⟩ ha' hb'

theorem k1Inf_attained {U : ℕ} (hU : 15 ≤ U) {d : ℤ} (hd : d.natAbs ≤ U) :
    ∃ a b : ℕ, a ≤ U ∧ b ≤ U ∧ isGap a = false ∧ isGap b = false ∧
      (a : ℤ) - (b : ℤ) = d ∧ a + b = k1Inf d := by
  suffices hpos : ∀ m : ℕ, m ≤ U → ∃ a b : ℕ, a ≤ U ∧ b ≤ U ∧
      isGap a = false ∧ isGap b = false ∧ (a : ℤ) - (b : ℤ) = (m : ℤ) ∧ a + b = k1Inf (m : ℤ) by
    rcases Int.natAbs_eq d with h | h
    · rw [h]; exact hpos d.natAbs hd
    · rcases hpos d.natAbs hd with ⟨a, b, haU, hbU, ha, hb, hsub, hadd⟩
      refine ⟨b, a, hbU, haU, hb, ha, by omega, ?_⟩
      have hkeq : k1Inf d = k1Inf (d.natAbs : ℤ) := by
        rw [k1Inf_def, k1Inf_def, Int.natAbs_natCast]
      omega
  intro m hm
  by_cases hgap : isGap m = false
  · refine ⟨m, 0, hm, by omega, hgap, by rw [isGap_def]; decide, by omega, ?_⟩
    rw [k1Inf_def]
    rw [isGap_def] at hgap
    have hm_ne : m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 6 ∧ m ≠ 7 ∧ m ≠ 11 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hgap
      tauto
    simp only [Int.natAbs_natCast]
    split <;> omega
  · have hgap_t : isGap m = true := Bool.eq_true_of_not_eq_false hgap
    rw [isGap_def] at hgap_t
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 7 ∨ m = 11 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hgap_t
      tauto
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨5, 4, by omega, by omega, by rw [isGap_def]; decide, by rw [isGap_def]; decide, by omega, by rw [k1Inf_def]; decide⟩
    · exact ⟨10, 8, by omega, by omega, by rw [isGap_def]; decide, by rw [isGap_def]; decide, by omega, by rw [k1Inf_def]; decide⟩
    · exact ⟨8, 5, by omega, by omega, by rw [isGap_def]; decide, by rw [isGap_def]; decide, by omega, by rw [k1Inf_def]; decide⟩
    · exact ⟨10, 4, by omega, by omega, by rw [isGap_def]; decide, by rw [isGap_def]; decide, by omega, by rw [k1Inf_def]; decide⟩
    · exact ⟨12, 5, by omega, by omega, by rw [isGap_def]; decide, by rw [isGap_def]; decide, by omega, by rw [k1Inf_def]; decide⟩
    · exact ⟨15, 4, by omega, by omega, by rw [isGap_def]; decide, by rw [isGap_def]; decide, by omega, by rw [k1Inf_def]; decide⟩

end C3eDual

end
