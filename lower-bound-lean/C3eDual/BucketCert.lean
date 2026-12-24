module

public import C3eDual.NumericHelpers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

public section

namespace C3eDual

open scoped Pointwise BigOperators


theorem nat_ble_iff (a : ℕ) : ∀ b, Nat.ble a b = true ↔ a ≤ b := by
  induction a with
  | zero => intro b; simp [Nat.ble]
  | succ a ih =>
    intro b
    cases b with
    | zero => simp [Nat.ble]
    | succ b => simp only [Nat.ble, ih b]; omega

private theorem nat_beq_iff (a : ℕ) : ∀ b, Nat.beq a b = true ↔ a = b := by
  induction a with
  | zero => intro b; cases b <;> simp [Nat.beq]
  | succ a ih =>
    intro b
    cases b with
    | zero => simp [Nat.beq]
    | succ b => simp only [Nat.beq, ih b]; omega

private def pick2 (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  Bool.casesOn (Nat.ble x.2.2 y.2.2) y x

private theorem pick2_cost (x y : ℕ × ℕ × ℕ) : (pick2 x y).2.2 = min x.2.2 y.2.2 := by
  dsimp only [pick2]
  cases h : Nat.ble x.2.2 y.2.2
  · have : ¬ x.2.2 ≤ y.2.2 := fun hle => Bool.noConfusion ((nat_ble_iff _ _).mpr hle ▸ h)
    rw [min_eq_right (by omega)]
  · rw [min_eq_left ((nat_ble_iff _ _).mp h)]

private theorem pick2_fst_le {x y : ℕ × ℕ × ℕ} {M : ℕ} (hx : x.1 ≤ M) (hy : y.1 ≤ M) :
    (pick2 x y).1 ≤ M := by
  dsimp only [pick2]; cases Nat.ble x.2.2 y.2.2 <;> assumption

private theorem pick2_invar {x y : ℕ × ℕ × ℕ}
    (hx : x.2.2 = paramW1 * x.1 + paramW2 * x.2.1)
    (hy : y.2.2 = paramW1 * y.1 + paramW2 * y.2.1) :
    (pick2 x y).2.2 = paramW1 * (pick2 x y).1 + paramW2 * (pick2 x y).2.1 := by
  dsimp only [pick2]; cases Nat.ble x.2.2 y.2.2 <;> assumption

private def cDInfTriple (r : ℕ) (q : ℤ) : ℕ × ℕ × ℕ :=
  let x0 := (k1Inf (r : ℤ), k1Inf q, paramW1 * k1Inf (r : ℤ) + paramW2 * k1Inf q)
  let x1 := (k1Inf ((r : ℤ) + 72), k1Inf (q - 71), paramW1 * k1Inf ((r : ℤ) + 72) + paramW2 * k1Inf (q - 71))
  let xm1 := (k1Inf ((r : ℤ) - 72), k1Inf (q + 71), paramW1 * k1Inf ((r : ℤ) - 72) + paramW2 * k1Inf (q + 71))
  let xm2 := (k1Inf ((r : ℤ) - 144), k1Inf (q + 142), paramW1 * k1Inf ((r : ℤ) - 144) + paramW2 * k1Inf (q + 142))
  pick2 (pick2 (pick2 x0 x1) xm1) xm2

def cDInfAB (r : ℕ) (q : ℤ) : ℕ × ℕ :=
  let p := cDInfTriple r q; (p.1, p.2.1)

private theorem min4_reassoc {α : Type*} [LinearOrder α] (a b c d : α) :
    min (min (min a b) c) d = min (min d c) (min a b) := by
  rw [min_assoc, min_comm c d, min_comm (min a b)]

private theorem cDInfTriple_cost (r : ℕ) (q : ℤ) : (cDInfTriple r q).2.2 = cDInf r q := by
  dsimp only [cDInfTriple]
  rw [pick2_cost, pick2_cost, pick2_cost, cDInf_def]
  simp only [cDShiftCost_def]
  have hm2a : (r : ℤ) + 72 * (-2) = (r : ℤ) - 144 := by ring
  have hm2b : q - 71 * (-2) = q + 142 := by ring
  have hm1a : (r : ℤ) + 72 * (-1) = (r : ℤ) - 72 := by ring
  have hm1b : q - 71 * (-1) = q + 71 := by ring
  have h0a : (r : ℤ) + 72 * 0 = (r : ℤ) := by ring
  have h0b : q - 71 * 0 = q := by ring
  have h1a : (r : ℤ) + 72 * 1 = (r : ℤ) + 72 := by ring
  have h1b : q - 71 * 1 = q - 71 := by ring
  rw [hm2a, hm2b, hm1a, hm1b, h0a, h0b, h1a, h1b]
  exact min4_reassoc _ _ _ _

theorem cDInfAB_eq (r : ℕ) (q : ℤ) :
    paramW1 * (cDInfAB r q).1 + paramW2 * (cDInfAB r q).2 = cDInf r q := by
  rw [← cDInfTriple_cost r q]
  dsimp only [cDInfAB, cDInfTriple]
  exact (pick2_invar (pick2_invar (pick2_invar rfl rfl) rfl) rfl).symm

private def pick2Z (x y : ℕ × ℤ × ℤ) : ℕ × ℤ × ℤ :=
  if y.2.2 < x.2.2 then y else x

private theorem pick2Z_cost (x y : ℕ × ℤ × ℤ) : (pick2Z x y).2.2 = min x.2.2 y.2.2 := by
  dsimp only [pick2Z]; split_ifs <;> omega

private def pick4Pair (a0 a1 am1 am2 : ℕ) (s0 s1 sm1 sm2 c0 c1 cm1 cm2 : ℤ) : ℕ × ℤ :=
  let p := pick2Z (pick2Z (pick2Z (a0, s0, c0) (a1, s1, c1)) (am1, sm1, cm1)) (am2, sm2, cm2)
  (p.1, p.2.1)

private def ite3Pair (a0 a1 am1 am2 : ℕ) (s0 s1 sm1 sm2 c0 c1 cm1 cm2 : ℤ) : ℕ × ℤ :=
  let p1 := if c1 < c0 then (a1, s1, c1) else (a0, s0, c0)
  let p2 := if cm1 < p1.2.2 then (am1, sm1, cm1) else p1
  let p3 := if cm2 < p2.2.2 then (am2, sm2, cm2) else p2
  (p3.1, p3.2.1)

private theorem ite3Pair_eq_pick4Pair (a0 a1 am1 am2 : ℕ) (s0 s1 sm1 sm2 : ℤ)
    (c0 c1 cm1 cm2 c0' c1' cm1' cm2' : ℤ)
    (h0 : c0 = c0') (h1 : c1 = c1') (hm1 : cm1 = cm1') (hm2 : cm2 = cm2') :
    ite3Pair a0 a1 am1 am2 s0 s1 sm1 sm2 c0 c1 cm1 cm2 =
    pick4Pair a0 a1 am1 am2 s0 s1 sm1 sm2 c0' c1' cm1' cm2' := by
  subst h0 h1 hm1 hm2; rfl

private theorem pick4Pair_eq_cost (w1 w2 : ℤ) (a0 a1 am1 am2 : ℕ) (s0 s1 sm1 sm2 c0 c1 cm1 cm2 : ℤ)
    (h0 : c0 = w1 * (a0 : ℤ) + w2 * s0)
    (h1 : c1 = w1 * (a1 : ℤ) + w2 * s1)
    (hm1 : cm1 = w1 * (am1 : ℤ) + w2 * sm1)
    (hm2 : cm2 = w1 * (am2 : ℤ) + w2 * sm2) :
    w1 * ((pick4Pair a0 a1 am1 am2 s0 s1 sm1 sm2 c0 c1 cm1 cm2).1 : ℤ) +
    w2 * (pick4Pair a0 a1 am1 am2 s0 s1 sm1 sm2 c0 c1 cm1 cm2).2 =
    (pick2Z (pick2Z (pick2Z (a0, s0, c0) (a1, s1, c1)) (am1, sm1, cm1)) (am2, sm2, cm2)).2.2 := by
  have hstep : ∀ x y : ℕ × ℤ × ℤ,
      x.2.2 = w1 * (x.1 : ℤ) + w2 * x.2.1 →
      y.2.2 = w1 * (y.1 : ℤ) + w2 * y.2.1 →
      (pick2Z x y).2.2 = w1 * ((pick2Z x y).1 : ℤ) + w2 * (pick2Z x y).2.1 := fun x y hx hy => by
    dsimp only [pick2Z]; split_ifs <;> assumption
  exact (hstep _ _ (hstep _ _ (hstep _ _ h0 h1) hm1) hm2).symm

private theorem int_add_zero_mul (a b : ℤ) : a = a + b * 0 := by ring
private theorem int_add_mul_eq (a b c : ℤ) : a + c * b = a + b * c := by ring
private theorem int_sub_mul_eq (a b c : ℤ) : a - c * b = a + b * (-c) := by ring

private def cDHiInterceptTriple (r : ℕ) : ℕ × ℤ × ℤ :=
  let x0 : ℕ × ℤ × ℤ := (k1Inf (r : ℤ), 0, (paramW1 * k1Inf (r : ℤ) : ℤ))
  let x1 : ℕ × ℤ × ℤ := (k1Inf ((r : ℤ) + 72), -71, (paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) - 71 * (paramW2 : ℤ))
  let xm1 : ℕ × ℤ × ℤ := (k1Inf ((r : ℤ) - 72), 71, (paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) + 71 * (paramW2 : ℤ))
  let xm2 : ℕ × ℤ × ℤ := (k1Inf ((r : ℤ) - 144), 142, (paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) + 142 * (paramW2 : ℤ))
  pick2Z (pick2Z (pick2Z x0 x1) xm1) xm2

def cDHiInterceptAB (r : ℕ) : ℕ × ℤ :=
  let p := cDHiInterceptTriple r; (p.1, p.2.1)

private theorem cDHiInterceptAB_eq_fst_snd (r : ℕ) :
    cDHiInterceptAB r = ((cDHiInterceptTriple r).1, (cDHiInterceptTriple r).2.1) := rfl

private theorem cDHiInterceptTriple_eq (r : ℕ) :
    cDHiInterceptTriple r =
      pick2Z (pick2Z (pick2Z
        (k1Inf (r : ℤ), 0, (paramW1 * k1Inf (r : ℤ) : ℤ))
        (k1Inf ((r : ℤ) + 72), -71, (paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) - 71 * (paramW2 : ℤ)))
        (k1Inf ((r : ℤ) - 72), 71, (paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) + 71 * (paramW2 : ℤ)))
        (k1Inf ((r : ℤ) - 144), 142, (paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) + 142 * (paramW2 : ℤ)) := rfl

private theorem cDHiInterceptAB_eq_pick4 (r : ℕ) :
    cDHiInterceptAB r =
      pick4Pair (k1Inf (r : ℤ)) (k1Inf ((r : ℤ) + 72)) (k1Inf ((r : ℤ) - 72)) (k1Inf ((r : ℤ) - 144))
        0 (-71) 71 142
        (paramW1 * k1Inf (r : ℤ) : ℤ)
        ((paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) - 71 * (paramW2 : ℤ))
        ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) + 71 * (paramW2 : ℤ))
        ((paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) + 142 * (paramW2 : ℤ)) := by
  rw [cDHiInterceptAB_eq_fst_snd, cDHiInterceptTriple_eq]; rfl

private theorem cDHiInterceptTriple_cost (r : ℕ) :
    (cDHiInterceptTriple r).2.2 = cDHiIntercept r := by
  rw [cDHiInterceptTriple_eq, pick2Z_cost, pick2Z_cost, pick2Z_cost, cDHiIntercept_def]
  exact min4_reassoc _ _ _ _

theorem cDHiInterceptAB_eq (r : ℕ) :
    (paramW1 * (cDHiInterceptAB r).1 : ℤ) + (paramW2 : ℤ) * (cDHiInterceptAB r).2 = cDHiIntercept r := by
  rw [← cDHiInterceptTriple_cost r, cDHiInterceptAB_eq_pick4, cDHiInterceptTriple_eq]
  exact pick4Pair_eq_cost (paramW1 : ℤ) (paramW2 : ℤ) _ _ _ _ _ _ _ _ _ _ _ _
    (int_add_zero_mul _ _) (int_sub_mul_eq _ _ 71) (int_add_mul_eq _ _ 71) (int_add_mul_eq _ _ 142)

private def cDLoInterceptTriple (r : ℕ) : ℕ × ℤ × ℤ :=
  let x0 : ℕ × ℤ × ℤ := (k1Inf (r : ℤ), 0, (paramW1 * k1Inf (r : ℤ) : ℤ))
  let x1 : ℕ × ℤ × ℤ := (k1Inf ((r : ℤ) + 72), 71, (paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) + 71 * (paramW2 : ℤ))
  let xm1 : ℕ × ℤ × ℤ := (k1Inf ((r : ℤ) - 72), -71, (paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ))
  let xm2 : ℕ × ℤ × ℤ := (k1Inf ((r : ℤ) - 144), -142, (paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * (paramW2 : ℤ))
  pick2Z (pick2Z (pick2Z x0 x1) xm1) xm2

def cDLoInterceptAB (r : ℕ) : ℕ × ℤ :=
  let p := cDLoInterceptTriple r; (p.1, p.2.1)

private theorem cDLoInterceptAB_eq_fst_snd (r : ℕ) :
    cDLoInterceptAB r = ((cDLoInterceptTriple r).1, (cDLoInterceptTriple r).2.1) := rfl

private theorem cDLoInterceptTriple_eq (r : ℕ) :
    cDLoInterceptTriple r =
      pick2Z (pick2Z (pick2Z
        (k1Inf (r : ℤ), 0, (paramW1 * k1Inf (r : ℤ) : ℤ))
        (k1Inf ((r : ℤ) + 72), 71, (paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) + 71 * (paramW2 : ℤ)))
        (k1Inf ((r : ℤ) - 72), -71, (paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ)))
        (k1Inf ((r : ℤ) - 144), -142, (paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * (paramW2 : ℤ)) := rfl

private theorem cDLoInterceptAB_eq_pick4 (r : ℕ) :
    cDLoInterceptAB r =
      pick4Pair (k1Inf (r : ℤ)) (k1Inf ((r : ℤ) + 72)) (k1Inf ((r : ℤ) - 72)) (k1Inf ((r : ℤ) - 144))
        0 71 (-71) (-142)
        (paramW1 * k1Inf (r : ℤ) : ℤ)
        ((paramW1 * k1Inf ((r : ℤ) + 72) : ℤ) + 71 * (paramW2 : ℤ))
        ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ))
        ((paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * (paramW2 : ℤ)) := by
  rw [cDLoInterceptAB_eq_fst_snd, cDLoInterceptTriple_eq]; rfl

private theorem cDLoInterceptTriple_cost (r : ℕ) :
    (cDLoInterceptTriple r).2.2 = cDLoIntercept r := by
  rw [cDLoInterceptTriple_eq, pick2Z_cost, pick2Z_cost, pick2Z_cost, cDLoIntercept_def]
  exact min4_reassoc _ _ _ _

theorem cDLoInterceptAB_eq (r : ℕ) :
    (paramW1 * (cDLoInterceptAB r).1 : ℤ) + (paramW2 : ℤ) * (cDLoInterceptAB r).2 = cDLoIntercept r := by
  rw [← cDLoInterceptTriple_cost r, cDLoInterceptAB_eq_pick4, cDLoInterceptTriple_eq]
  exact pick4Pair_eq_cost (paramW1 : ℤ) (paramW2 : ℤ) _ _ _ _ _ _ _ _ _ _ _ _
    (int_add_zero_mul _ _) (int_add_mul_eq _ _ 71) (int_sub_mul_eq _ _ 71) (int_sub_mul_eq _ _ 142)


private theorem getP_of_pack_sum {p tot : ℕ} {f : ℕ → ℕ}
    (hp : p = ∑ i ∈ Finset.range 1024, f i * 2 ^ (128 * i))
    (htot : tot = ∑ i ∈ Finset.range 1024, f i)
    (hlt : tot < BASE128) :
    ∀ i < 1024, getP p i = f i := by
  have hbound : ∀ i < 1024, f i < 2 ^ 128 := fun i hi => by
    have hle : f i ≤ ∑ j ∈ Finset.range 1024, f j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    rw [← htot] at hle
    rw [BASE128_eq] at hlt
    exact lt_of_le_of_lt hle hlt
  intro i hi
  rw [hp, getP_packSum 1024 f hbound i, ite_eq_left hi]

private theorem pack_sum_fiberwise {α : Type*} [DecidableEq α] (S : Finset α) (idx v : α → ℕ)
    (hmaps : ∀ x ∈ S, idx x < 1024) :
    ∑ x ∈ S, v x * 2 ^ (128 * idx x) =
      ∑ i ∈ Finset.range 1024, (∑ x ∈ S.filter (fun x => idx x = i), v x) * 2 ^ (128 * i) ∧
    ∑ x ∈ S, v x =
      ∑ i ∈ Finset.range 1024, ∑ x ∈ S.filter (fun x => idx x = i), v x := by
  have hm : ∀ x ∈ S, idx x ∈ Finset.range 1024 := fun x hx => Finset.mem_range.mpr (hmaps x hx)
  constructor
  · rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · exact (Finset.sum_fiberwise_of_maps_to hm v).symm

private theorem single_term_pack_sum {i0 v : ℕ} (hi0 : i0 < 1024) :
    v * 2 ^ (128 * i0) = ∑ i ∈ Finset.range 1024, (if i0 = i then v else 0) * 2 ^ (128 * i) ∧
    v = ∑ i ∈ Finset.range 1024, (if i0 = i then v else 0) := by
  constructor
  · rw [Finset.sum_eq_single i0]
    · simp only [ite_true]
    · intro i _ hne; simp only [hne.symm, ite_false, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi0) hnot
  · rw [Finset.sum_eq_single i0]
    · simp only [ite_true]
    · intro i _ hne; simp only [hne.symm, ite_false]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi0) hnot

private theorem getP_of_pack_sum_bound {p : ℕ} {f : ℕ → ℕ}
    (hp : p = ∑ i ∈ Finset.range 1024, f i * 2 ^ (128 * i))
    (hf : ∀ i < 1024, f i < 2 ^ 128) :
    ∀ i < 1024, getP p i = f i := fun i hi => by
  rw [hp, getP_packSum 1024 f hf i, ite_eq_left hi]


abbrev StripAcc := ℕ × ℕ × ℕ × ℕ × Bool
abbrev StripRes := ℕ × ℕ × Bool

theorem k1B_eq (d : ℤ) : k1B d.natAbs = k1Inf d := by
  rw [k1Inf_def]
  by_cases h12 : 12 ≤ d.natAbs
  · have hble : Nat.ble 12 d.natAbs = true := (nat_ble_iff 12 d.natAbs).mpr h12
    dsimp only [k1B]; rw [hble]; dsimp only [cond]
    split <;> omega
  · have hlt : d.natAbs < 12 := by omega
    generalize d.natAbs = u at hlt ⊢
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨
        u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem absD_eq (a b : ℕ) : absD a b = ((a : ℤ) - (b : ℤ)).natAbs := by
  dsimp only [absD]
  cases h : Nat.ble a b
  · have hgt : ¬ a ≤ b := by intro hle; rw [(nat_ble_iff a b).mpr hle] at h; exact Bool.noConfusion h
    dsimp only [cond]; omega
  · have hle : a ≤ b := (nat_ble_iff a b).mp h
    dsimp only [cond]; omega

private theorem cDHiIntB_eq_ite3 (r : ℕ) :
    cDHiIntB r = ite3Pair (k1B r) (k1B (r + 72)) (k1B (absD r 72)) (k1B (absD r 144))
      0 (-71) 71 142
      ((cW1 * k1B r : Nat) : Int)
      (((cW1 * k1B (r + 72) : Nat) : Int) - 71 * (cW2 : Int))
      (((cW1 * k1B (absD r 72) : Nat) : Int) + 71 * (cW2 : Int))
      (((cW1 * k1B (absD r 144) : Nat) : Int) + 142 * (cW2 : Int)) := rfl

private theorem cDLoIntB_eq_ite3 (r : ℕ) :
    cDLoIntB r = ite3Pair (k1B r) (k1B (r + 72)) (k1B (absD r 72)) (k1B (absD r 144))
      0 71 (-71) (-142)
      ((cW1 * k1B r : Nat) : Int)
      (((cW1 * k1B (r + 72) : Nat) : Int) + 71 * (cW2 : Int))
      (((cW1 * k1B (absD r 72) : Nat) : Int) - 71 * (cW2 : Int))
      (((cW1 * k1B (absD r 144) : Nat) : Int) - 142 * (cW2 : Int)) := rfl

private theorem cDHiIntB_eq (r : ℕ) : cDHiIntB r = cDHiInterceptAB r := by
  have h0 : k1B r = k1Inf (r : ℤ) := by simpa using k1B_eq (r : ℤ)
  have h1 : k1B (r + 72) = k1Inf ((r : ℤ) + 72) := by
    have : ((r : ℤ) + 72).natAbs = r + 72 := by omega
    rw [← this]; exact k1B_eq _
  have hm1 : k1B (absD r 72) = k1Inf ((r : ℤ) - 72) := by rw [absD_eq]; exact k1B_eq _
  have hm2 : k1B (absD r 144) = k1Inf ((r : ℤ) - 144) := by rw [absD_eq]; exact k1B_eq _
  rw [cDHiIntB_eq_ite3, cDHiInterceptAB_eq_fst_snd, cDHiInterceptTriple_eq]
  rw [h0, h1, hm1, hm2]
  exact ite3Pair_eq_pick4Pair _ _ _ _ 0 (-71) 71 142 _ _ _ _ _ _ _ _
    (by rw [cW1_eq, Nat.cast_mul])
    (by rw [cW1_eq, cW2_eq, Nat.cast_mul])
    (by rw [cW1_eq, cW2_eq, Nat.cast_mul])
    (by rw [cW1_eq, cW2_eq, Nat.cast_mul])

private theorem cDLoIntB_eq (r : ℕ) : cDLoIntB r = cDLoInterceptAB r := by
  have h0 : k1B r = k1Inf (r : ℤ) := by simpa using k1B_eq (r : ℤ)
  have h1 : k1B (r + 72) = k1Inf ((r : ℤ) + 72) := by
    have : ((r : ℤ) + 72).natAbs = r + 72 := by omega
    rw [← this]; exact k1B_eq _
  have hm1 : k1B (absD r 72) = k1Inf ((r : ℤ) - 72) := by rw [absD_eq]; exact k1B_eq _
  have hm2 : k1B (absD r 144) = k1Inf ((r : ℤ) - 144) := by rw [absD_eq]; exact k1B_eq _
  rw [cDLoIntB_eq_ite3, cDLoInterceptAB_eq_fst_snd, cDLoInterceptTriple_eq]
  rw [h0, h1, hm1, hm2]
  exact ite3Pair_eq_pick4Pair _ _ _ _ 0 71 (-71) (-142) _ _ _ _ _ _ _ _
    (by rw [cW1_eq, Nat.cast_mul])
    (by rw [cW1_eq, cW2_eq, Nat.cast_mul])
    (by rw [cW1_eq, cW2_eq, Nat.cast_mul])
    (by rw [cW1_eq, cW2_eq, Nat.cast_mul])

private theorem cDInfAB_fst_le {r : ℕ} (hr : r < 72) (q : ℤ) : (cDInfAB r q).1 ≤ 220 := by
  have hle : ∀ d : ℤ, d.natAbs ≤ 144 → k1Inf d ≤ 220 := fun d hd => by
    by_cases h12 : 12 ≤ d.natAbs
    · rw [k1Inf_eq_natAbs_of_ge12 h12]; omega
    · have := k1Inf_le_nineteen_of_lt12 (by omega : d.natAbs < 12); omega
  have h0 := hle (r : ℤ) (by omega)
  have h1 := hle ((r : ℤ) + 72) (by omega)
  have hm1 := hle ((r : ℤ) - 72) (by omega)
  have hm2 := hle ((r : ℤ) - 144) (by omega)
  dsimp only [cDInfAB, cDInfTriple]
  exact pick2_fst_le (pick2_fst_le (pick2_fst_le h0 h1) hm1) hm2

private theorem bool_cases_prop {α : Type} {P : α → Prop} (b : Bool) (x y : α)
    (hx : P x) (hy : P y) : P (Bool.casesOn b x y) := by
  cases b <;> assumption

private theorem pick4S_unfold {α : Type} (v0 wa0 b0 v1 wa1 b1 vm1 wam1 bm1 vm2 wam2 bm2 : ℕ)
    (k : ℕ → ℕ → ℕ → α) :
    pick4S v0 wa0 b0 v1 wa1 b1 vm1 wam1 bm1 vm2 wam2 bm2 k =
    (let c0 := wa0 + cW2 * b0
     let c1 := wa1 + cW2 * b1
     let cm1 := wam1 + cW2 * bm1
     let cm2 := wam2 + cW2 * bm2
     Bool.casesOn (Nat.ble c0 c1)
       (Bool.casesOn (Nat.ble c1 cm1)
         (Bool.casesOn (Nat.ble cm1 cm2) (k vm2 bm2 cm2) (k vm1 bm1 cm1))
         (Bool.casesOn (Nat.ble c1 cm2) (k vm2 bm2 cm2) (k v1 b1 c1)))
       (Bool.casesOn (Nat.ble c0 cm1)
         (Bool.casesOn (Nat.ble cm1 cm2) (k vm2 bm2 cm2) (k vm1 bm1 cm1))
         (Bool.casesOn (Nat.ble c0 cm2) (k vm2 bm2 cm2) (k v0 b0 c0)))) := by
  unfold pick4S
  rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq,
      strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq]

private theorem pick4S_prop {α : Type} {P : α → Prop}
    (v0 wa0 b0 v1 wa1 b1 vm1 wam1 bm1 vm2 wam2 bm2 : ℕ) (k : ℕ → ℕ → ℕ → α)
    (hk : ∀ v b c, P (k v b c)) :
    P (pick4S v0 wa0 b0 v1 wa1 b1 vm1 wam1 bm1 vm2 wam2 bm2 k) := by
  rw [pick4S_unfold]; dsimp only
  apply bool_cases_prop <;> apply bool_cases_prop <;> apply bool_cases_prop <;> exact hk _ _ _

private theorem pick4S_eq_pick2 {α : Type} (f : ℕ → ℕ)
    (a0 b0 a1 b1 am1 bm1 am2 bm2 : ℕ) (k : ℕ → ℕ → ℕ → α) :
    pick4S (f a0) (cW1 * a0) b0 (f a1) (cW1 * a1) b1
           (f am1) (cW1 * am1) bm1 (f am2) (cW1 * am2) bm2 k =
    (let x0 := (a0, b0, paramW1 * a0 + paramW2 * b0)
     let x1 := (a1, b1, paramW1 * a1 + paramW2 * b1)
     let xm1 := (am1, bm1, paramW1 * am1 + paramW2 * bm1)
     let xm2 := (am2, bm2, paramW1 * am2 + paramW2 * bm2)
     let p := pick2 (pick2 (pick2 x0 x1) xm1) xm2
     k (f p.1) p.2.1 p.2.2) := by
  rw [pick4S_unfold, cW1_eq, cW2_eq]
  dsimp only [pick2]
  cases Nat.ble (paramW1 * a0 + paramW2 * b0) (paramW1 * a1 + paramW2 * b1) <;> dsimp only
  · cases Nat.ble (paramW1 * a1 + paramW2 * b1) (paramW1 * am1 + paramW2 * bm1) <;> dsimp only
    · cases Nat.ble (paramW1 * am1 + paramW2 * bm1) (paramW1 * am2 + paramW2 * bm2) <;> rfl
    · cases Nat.ble (paramW1 * a1 + paramW2 * b1) (paramW1 * am2 + paramW2 * bm2) <;> rfl
  · cases Nat.ble (paramW1 * a0 + paramW2 * b0) (paramW1 * am1 + paramW2 * bm1) <;> dsimp only
    · cases Nat.ble (paramW1 * am1 + paramW2 * bm1) (paramW1 * am2 + paramW2 * bm2) <;> rfl
    · cases Nat.ble (paramW1 * a0 + paramW2 * b0) (paramW1 * am2 + paramW2 * bm2) <;> rfl

private theorem pick4S_eq_cDInfAB {α : Type} (x1p : ℕ) (r : ℕ) (q : ℤ) (k : ℕ → ℕ → ℕ → α) :
    pick4S (getP x1p (k1B r)) (cW1 * k1B r) (k1Inf q)
           (getP x1p (k1B (r + 72))) (cW1 * k1B (r + 72)) (k1Inf (q - 71))
           (getP x1p (k1B (absD r 72))) (cW1 * k1B (absD r 72)) (k1Inf (q + 71))
           (getP x1p (k1B (absD r 144))) (cW1 * k1B (absD r 144)) (k1Inf (q + 142)) k =
    k (getP x1p (cDInfAB r q).1) (cDInfAB r q).2 (cDInf r q) := by
  have h0 : k1B r = k1Inf (r : ℤ) := by simpa using k1B_eq (r : ℤ)
  have h1 : k1B (r + 72) = k1Inf ((r : ℤ) + 72) := by
    have : ((r : ℤ) + 72).natAbs = r + 72 := by omega
    rw [← this]; exact k1B_eq _
  have hm1 : k1B (absD r 72) = k1Inf ((r : ℤ) - 72) := by rw [absD_eq]; exact k1B_eq _
  have hm2 : k1B (absD r 144) = k1Inf ((r : ℤ) - 144) := by rw [absD_eq]; exact k1B_eq _
  rw [h0, h1, hm1, hm2, ← cDInfTriple_cost r q]
  exact pick4S_eq_pick2 (getP x1p)
    (k1Inf (r : ℤ)) (k1Inf q) (k1Inf ((r : ℤ) + 72)) (k1Inf (q - 71))
    (k1Inf ((r : ℤ) - 72)) (k1Inf (q + 71)) (k1Inf ((r : ℤ) - 144)) (k1Inf (q + 142)) k

theorem checkStripChunk_sound {sr : ℕ} {sq Qlo Qhi : ℤ} {bw : ℕ} {bkFlip : Bool}
    {r0 n : ℕ} {dataA dataB : List (List (ℕ × ℕ))}
    (h : checkStripChunk sr sq Qlo Qhi bw bkFlip r0 n dataA dataB = true) :
    let st := stripChunkF (buildPowHi cX1Hi 220) (buildPowHi cX2Hi 600) cInv1mx2Hi sr sq Qlo Qhi bw bkFlip n r0 0 0 true
    st.2.2 = true ∧ st.1 = packChunks dataA ∧ st.2.1 = packChunks dataB := by
  dsimp only [checkStripChunk] at h
  rw [strictNat_eq, strictNat_eq, let3s_eq, strictNat_eq, strictNat_eq] at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h12, hB⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hok, hA⟩
  exact ⟨hok, (nat_beq_iff _ _).mp hA, (nat_beq_iff _ _).mp hB⟩

private theorem exp_w1w2_le_mulHi {βD : ℝ} {x1p x2p : ℕ}
    (hx1 : ∀ k ≤ 220, Real.exp (-βD * (paramW1 : ℝ)) ^ k ≤ (getP x1p k : ℝ) / (SC : ℝ))
    (hx2 : ∀ k ≤ 600, Real.exp (-βD * (paramW2 : ℝ)) ^ k ≤ (getP x2p k : ℝ) / (SC : ℝ))
    {a b : ℕ} (ha : a ≤ 220) (hb : b ≤ 600) :
    Real.exp (-βD * ((paramW1 * a + paramW2 * b : ℕ) : ℝ)) ≤
      (mulHi (getP x1p a) (getP x2p b) : ℝ) / (SC : ℝ) := by
  have heq : Real.exp (-βD * ((paramW1 * a + paramW2 * b : ℕ) : ℝ)) =
      Real.exp (-βD * (paramW1 : ℝ)) ^ a * Real.exp (-βD * (paramW2 : ℝ)) ^ b := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [heq]
  exact (mul_le_mul (hx1 a ha) (hx2 b hb) (pow_nonneg (Real.exp_pos _).le _) (by positivity)).trans (le_mulHi _ _)

private theorem exp_tail_le_mulHi {βD : ℝ} {x1p x2p : ℕ} {inv1mx2 : ℕ}
    (hx1 : ∀ k ≤ 220, Real.exp (-βD * (paramW1 : ℝ)) ^ k ≤ (getP x1p k : ℝ) / (SC : ℝ))
    (hx2 : ∀ k ≤ 600, Real.exp (-βD * (paramW2 : ℝ)) ^ k ≤ (getP x2p k : ℝ) / (SC : ℝ))
    (hinv : 1 / (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤ (inv1mx2 : ℝ) / (SC : ℝ))
    (h1mx2 : 0 < 1 - Real.exp (-βD * (paramW2 : ℝ)))
    {a : ℕ} {b : ℤ} (ha : a ≤ 220) (hb0 : 0 ≤ b) (hb : b ≤ 600) :
    Real.exp (-βD * (((paramW1 * a : ℤ) + (paramW2 : ℤ) * b : ℤ) : ℝ)) /
      (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤
      (mulHi (getP x1p a) (mulHi (getP x2p b.toNat) inv1mx2) : ℝ) / (SC : ℝ) := by
  have hbnat : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb0
  have heq : Real.exp (-βD * (((paramW1 * a : ℤ) + (paramW2 : ℤ) * b : ℤ) : ℝ)) /
      (1 - Real.exp (-βD * (paramW2 : ℝ))) =
      Real.exp (-βD * (paramW1 : ℝ)) ^ a *
      (Real.exp (-βD * (paramW2 : ℝ)) ^ b.toNat * (1 / (1 - Real.exp (-βD * (paramW2 : ℝ))))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add, mul_one_div]
    congr 1; congr 1
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ← hbnat]
    ring
  rw [heq]
  have h2 : Real.exp (-βD * (paramW2 : ℝ)) ^ b.toNat * (1 / (1 - Real.exp (-βD * (paramW2 : ℝ)))) ≤
      (mulHi (getP x2p b.toNat) inv1mx2 : ℝ) / (SC : ℝ) :=
    (mul_le_mul (hx2 b.toNat (by omega)) hinv (by positivity) (by positivity)).trans (le_mulHi _ _)
  exact (mul_le_mul (hx1 a ha) h2 (by positivity) (by positivity)).trans (le_mulHi _ _)

private def stripPtVA (x1p x2p : ℕ) (r : ℕ) (q : ℤ) : ℕ :=
  let ab := cDInfAB r q; mulHi (getP x1p ab.1) (getP x2p ab.2)

private def stripPtBk (bw : ℤ) (bkFlip : Bool) (r r2 : ℕ) (dq : ℤ) (q : ℤ) : ℤ :=
  let ab1 := cDInfAB r q
  let ab2 := cDInfAB r2 (q + dq)
  let c1 : ℤ := (cW1 * ab1.1 + cW2 * ab1.2 : ℕ)
  let c2 : ℤ := (cW1 * ab2.1 + cW2 * ab2.2 : ℕ)
  (if bkFlip then c2 - c1 else c1 - c2) / bw

private theorem stripPtBk_eq (bw : ℤ) (bkFlip : Bool) (r r2 : ℕ) (dq q : ℤ) :
    stripPtBk bw bkFlip r r2 dq q =
    (if bkFlip then (cDInf r2 (q + dq) : ℤ) - (cDInf r q : ℤ)
     else (cDInf r q : ℤ) - (cDInf r2 (q + dq) : ℤ)) / bw := by
  dsimp only [stripPtBk]
  rw [cW1_eq, cW2_eq, cDInfAB_eq, cDInfAB_eq]

private theorem stripStepF_false (x2p bw512 bw : ℕ) (bkFlip : Bool)
    (v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 : ℕ) :
    ∀ rem off pA pB,
      (stripStepF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2
        u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 rem off pA pB false).2.2 = false := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro off pA pB
    dsimp only [stripStepF]
    refine pick4S_prop (P := fun st : ℕ × ℕ × Bool => st.2.2 = false) _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => ?_
    refine pick4S_prop (P := fun st : ℕ × ℕ × Bool => st.2.2 = false) _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => ?_
    apply bool_cases_prop (P := fun st : ℕ × ℕ × Bool => st.2.2 = false)
    · exact ih _ _ _
    · rw [strictNat_eq]
      apply bool_cases_prop (P := fun st : ℕ × ℕ × Bool => st.2.2 = false) <;> exact ih _ _ _

private theorem stripStepF_spec (x1p x2p bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (r r2 : ℕ) (dq q0 : ℤ) (z1 z2 : ℕ) (hz1 : q0 = -(z1 : ℤ)) (hz2 : q0 + dq = -(z2 : ℤ)) :
    ∀ rem off pA pB ok,
      let st := stripStepF x2p (512 * bw) bw bkFlip
        (getP x1p (k1B r)) (cW1 * k1B r)
        (getP x1p (k1B (r + 72))) (cW1 * k1B (r + 72))
        (getP x1p (k1B (absD r 72))) (cW1 * k1B (absD r 72))
        (getP x1p (k1B (absD r 144))) (cW1 * k1B (absD r 144))
        (getP x1p (k1B r2)) (cW1 * k1B r2)
        (getP x1p (k1B (r2 + 72))) (cW1 * k1B (r2 + 72))
        (getP x1p (k1B (absD r2 72))) (cW1 * k1B (absD r2 72))
        (getP x1p (k1B (absD r2 144))) (cW1 * k1B (absD r2 144))
        z1 z2 rem off pA pB ok
      st.2.2 = true →
      ok = true ∧
      (∀ j < rem,
        let q := q0 + ((off + j : ℕ) : ℤ);
        let bk := stripPtBk (bw : ℤ) bkFlip r r2 dq q;
        -512 ≤ bk ∧ bk < 512 ∧
        (cDInfAB r q).2 ≤ 600 ∧ (cDInfAB r2 (q + dq)).2 ≤ 600) ∧
      st.1 = pA + ∑ j ∈ Finset.range rem,
        stripPtVA x1p x2p r (q0 + ((off + j : ℕ) : ℤ)) *
          2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + ((off + j : ℕ) : ℤ)) + 512).toNat) ∧
      st.2.1 = pB + ∑ j ∈ Finset.range rem,
        stripPtVA x1p x2p r2 (q0 + ((off + j : ℕ) : ℤ) + dq) *
          2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + ((off + j : ℕ) : ℤ)) + 512).toNat) := by
  intro rem
  induction rem with
  | zero =>
    intro off pA pB ok st hok
    exact ⟨hok, fun j hj => by omega,
      by simp only [st, stripStepF, Finset.range_zero, Finset.sum_empty, Nat.add_zero],
      by simp only [st, stripStepF, Finset.range_zero, Finset.sum_empty, Nat.add_zero]⟩
  | succ m ih =>
    intro off pA pB ok st hok
    dsimp only [st, stripStepF] at hok ⊢
    set q : ℤ := q0 + (off : ℤ)
    have hq0 : k1B (absD off z1) = k1Inf q := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    have hq1 : k1B (absD off (z1 + 71)) = k1Inf (q - 71) := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    have hqm1 : k1B (absD (off + 71) z1) = k1Inf (q + 71) := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    have hqm2 : k1B (absD (off + 142) z1) = k1Inf (q + 142) := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    have hq20 : k1B (absD off z2) = k1Inf (q + dq) := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    have hq21 : k1B (absD off (z2 + 71)) = k1Inf (q + dq - 71) := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    have hq2m1 : k1B (absD (off + 71) z2) = k1Inf (q + dq + 71) := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    have hq2m2 : k1B (absD (off + 142) z2) = k1Inf (q + dq + 142) := by
      rw [absD_eq, k1B_eq]; exact congrArg k1Inf (by omega)
    rw [hq0, hq1, hqm1, hqm2, pick4S_eq_cDInfAB x1p r q,
        hq20, hq21, hq2m1, hq2m2, pick4S_eq_cDInfAB x1p r2 (q + dq)] at hok ⊢
    set lhs := cond bkFlip (cDInf r2 (q + dq) + 512 * bw) (cDInf r q + 512 * bw)
    set rhs := cond bkFlip (cDInf r q) (cDInf r2 (q + dq))
    cases hble1 : Nat.ble rhs lhs
    · rw [hble1] at hok; dsimp only at hok
      rw [stripStepF_false] at hok; exact absurd hok Bool.false_ne_true
    · rw [hble1] at hok; dsimp only at hok ⊢
      rw [strictNat_eq] at hok ⊢
      have hrhs_le : rhs ≤ lhs := (nat_ble_iff rhs lhs).mp hble1
      cases hble2 : (Nat.ble ((lhs - rhs) / bw) 1023 &&
          Nat.ble (cDInfAB r q).2 600 && Nat.ble (cDInfAB r2 (q + dq)).2 600)
      · rw [hble2] at hok; dsimp only at hok
        rw [stripStepF_false] at hok; exact absurd hok Bool.false_ne_true
      · rw [hble2] at hok; dsimp only at hok ⊢
        rcases Bool.and_eq_true_iff.mp hble2 with ⟨hble2a, hb2_b⟩
        rcases Bool.and_eq_true_iff.mp hble2a with ⟨hidx_b, hb1_b⟩
        have hidx_le : (lhs - rhs) / bw ≤ 1023 := (nat_ble_iff _ _).mp hidx_b
        have hb1_le : (cDInfAB r q).2 ≤ 600 := (nat_ble_iff _ _).mp hb1_b
        have hb2_le : (cDInfAB r2 (q + dq)).2 ≤ 600 := (nat_ble_iff _ _).mp hb2_b
        have hdiff_eq : ((lhs - rhs : ℕ) : ℤ) =
            (if bkFlip then (cDInf r2 (q + dq) : ℤ) - (cDInf r q : ℤ)
             else (cDInf r q : ℤ) - (cDInf r2 (q + dq) : ℤ)) + 512 * (bw : ℤ) := by
          rw [Nat.cast_sub hrhs_le]; dsimp only [lhs, rhs]
          cases bkFlip <;> simp only [cond, Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> ring
        have hnat_div : (((lhs - rhs) / bw : ℕ) : ℤ) = ((lhs - rhs : ℕ) : ℤ) / (bw : ℤ) := by
          have hdm := Nat.div_add_mod (lhs - rhs) bw
          have hlt := Nat.mod_lt (lhs - rhs) hbw
          have h1 : ((lhs - rhs : ℕ) : ℤ) = (bw : ℤ) * (((lhs - rhs) / bw : ℕ) : ℤ) + (((lhs - rhs) % bw : ℕ) : ℤ) := by
            exact_mod_cast hdm.symm
          rw [h1, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.add_zero]
        have hbk_add : stripPtBk (bw : ℤ) bkFlip r r2 dq q + 512 = (((lhs - rhs) / bw : ℕ) : ℤ) := by
          rw [stripPtBk_eq, hnat_div, hdiff_eq]
          exact (Int.add_mul_ediv_right _ 512 (by omega : (bw : ℤ) ≠ 0)).symm
        have hbk_lo : -512 ≤ stripPtBk (bw : ℤ) bkFlip r r2 dq q := by
          have h0 : (0 : ℤ) ≤ (((lhs - rhs) / bw : ℕ) : ℤ) := Nat.cast_nonneg _
          linarith only [hbk_add, h0]
        have hbk_hi : stripPtBk (bw : ℤ) bkFlip r r2 dq q < 512 := by
          have h1 : (((lhs - rhs) / bw : ℕ) : ℤ) ≤ 1023 := by exact_mod_cast hidx_le
          linarith only [hbk_add, h1]
        have hidx_eq : (lhs - rhs) / bw = (stripPtBk (bw : ℤ) bkFlip r r2 dq q + 512).toNat := by
          rw [hbk_add, Int.toNat_natCast]
        rcases ih (off + 1)
            (addP pA ((lhs - rhs) / bw) (mulHi (getP x1p (cDInfAB r q).1) (getP x2p (cDInfAB r q).2)))
            (addP pB ((lhs - rhs) / bw) (mulHi (getP x1p (cDInfAB r2 (q + dq)).1) (getP x2p (cDInfAB r2 (q + dq)).2)))
            ok hok with ⟨hok0, hbd, hpA, hpB⟩
        have hshift : ∀ f : ℕ → ℕ,
            f off + ∑ j ∈ Finset.range m, f (off + 1 + j) = ∑ j ∈ Finset.range (m + 1), f (off + j) := by
          intro f
          rw [Finset.sum_range_succ']
          have hcon : ∑ j ∈ Finset.range m, f (off + 1 + j) = ∑ j ∈ Finset.range m, f (off + (j + 1)) :=
            Finset.sum_congr rfl fun j _ => congrArg f (by omega)
          rw [hcon, Nat.add_zero, Nat.add_comm]
        refine ⟨hok0, ?_, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero =>
            have hqz : q0 + ((off + 0 : ℕ) : ℤ) = q := by simp [q]
            rw [hqz]; exact ⟨hbk_lo, hbk_hi, hb1_le, hb2_le⟩
          | succ j' =>
            have hqs : q0 + ((off + (j' + 1) : ℕ) : ℤ) = q0 + ((off + 1 + j' : ℕ) : ℤ) := by push_cast; ring
            rw [hqs]; exact hbd j' (by omega)
        · rw [hpA, addP_eq, hidx_eq, Nat.add_assoc]
          exact congrArg (pA + ·) (hshift fun k =>
            stripPtVA x1p x2p r (q0 + (k : ℤ)) *
              2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + (k : ℤ)) + 512).toNat))
        · rw [hpB, addP_eq, hidx_eq, Nat.add_assoc]
          exact congrArg (pB + ·) (hshift fun k =>
            stripPtVA x1p x2p r2 (q0 + (k : ℤ) + dq) *
              2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + (k : ℤ)) + 512).toNat))

private theorem stripBlkF_spec (x1p x2p bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (r r2 : ℕ) (dq q0 : ℤ) (z1 z2 : ℕ) (hz1 : q0 = -(z1 : ℤ)) (hz2 : q0 + dq = -(z2 : ℤ)) :
    ∀ blk off pA pB ok,
      let st := stripBlkF x2p (512 * bw) bw bkFlip
        (getP x1p (k1B r)) (cW1 * k1B r)
        (getP x1p (k1B (r + 72))) (cW1 * k1B (r + 72))
        (getP x1p (k1B (absD r 72))) (cW1 * k1B (absD r 72))
        (getP x1p (k1B (absD r 144))) (cW1 * k1B (absD r 144))
        (getP x1p (k1B r2)) (cW1 * k1B r2)
        (getP x1p (k1B (r2 + 72))) (cW1 * k1B (r2 + 72))
        (getP x1p (k1B (absD r2 72))) (cW1 * k1B (absD r2 72))
        (getP x1p (k1B (absD r2 144))) (cW1 * k1B (absD r2 144))
        z1 z2 blk off pA pB ok
      st.2.2 = true →
      ok = true ∧
      (∀ j < 64 * blk,
        let q := q0 + ((off + j : ℕ) : ℤ);
        let bk := stripPtBk (bw : ℤ) bkFlip r r2 dq q;
        -512 ≤ bk ∧ bk < 512 ∧
        (cDInfAB r q).2 ≤ 600 ∧ (cDInfAB r2 (q + dq)).2 ≤ 600) ∧
      st.1 = pA + ∑ j ∈ Finset.range (64 * blk),
        stripPtVA x1p x2p r (q0 + ((off + j : ℕ) : ℤ)) *
          2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + ((off + j : ℕ) : ℤ)) + 512).toNat) ∧
      st.2.1 = pB + ∑ j ∈ Finset.range (64 * blk),
        stripPtVA x1p x2p r2 (q0 + ((off + j : ℕ) : ℤ) + dq) *
          2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + ((off + j : ℕ) : ℤ)) + 512).toNat) := by
  intro blk
  induction blk with
  | zero =>
    intro off pA pB ok st hok
    exact ⟨hok, fun j hj => by omega,
      by simp only [st, stripBlkF, Nat.mul_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero],
      by simp only [st, stripBlkF, Nat.mul_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]⟩
  | succ m ih =>
    intro off pA pB ok st hok
    dsimp only [st, stripBlkF] at hok ⊢
    rw [let3s_eq] at hok ⊢
    rcases h1 : stripStepF x2p (512 * bw) bw bkFlip
        (getP x1p (k1B r)) (cW1 * k1B r) (getP x1p (k1B (r + 72))) (cW1 * k1B (r + 72))
        (getP x1p (k1B (absD r 72))) (cW1 * k1B (absD r 72)) (getP x1p (k1B (absD r 144))) (cW1 * k1B (absD r 144))
        (getP x1p (k1B r2)) (cW1 * k1B r2) (getP x1p (k1B (r2 + 72))) (cW1 * k1B (r2 + 72))
        (getP x1p (k1B (absD r2 72))) (cW1 * k1B (absD r2 72)) (getP x1p (k1B (absD r2 144))) (cW1 * k1B (absD r2 144))
        z1 z2 64 off pA pB ok with ⟨pA1, pB1, ok1⟩
    rw [h1] at hok; dsimp only at hok ⊢
    rcases ih (off + 64) pA1 pB1 ok1 hok with ⟨hok1, hbd2, hpA2, hpB2⟩
    have hs1 := stripStepF_spec x1p x2p bw hbw bkFlip r r2 dq q0 z1 z2 hz1 hz2 64 off pA pB ok
    rw [h1] at hs1; dsimp only at hs1
    rcases hs1 hok1 with ⟨hok0, hbd1, hpA1, hpB1⟩
    have hsplit : ∀ f : ℕ → ℕ,
        (∑ j ∈ Finset.range 64, f (off + j)) + ∑ j ∈ Finset.range (64 * m), f (off + 64 + j) =
        ∑ j ∈ Finset.range (64 * (m + 1)), f (off + j) := by
      intro f
      rw [show 64 * (m + 1) = 64 + 64 * m by omega, Finset.sum_range_add]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => congrArg f (by omega))
    refine ⟨hok0, ?_, ?_, ?_⟩
    · intro j hj
      by_cases h64 : j < 64
      · exact hbd1 j h64
      · have hq1 : q0 + ((off + j : ℕ) : ℤ) = q0 + ((off + 64 + (j - 64) : ℕ) : ℤ) := by omega
        rw [hq1]; exact hbd2 (j - 64) (by omega)
    · rw [hpA2, hpA1, Nat.add_assoc]
      exact congrArg (pA + ·) (hsplit fun k =>
        stripPtVA x1p x2p r (q0 + (k : ℤ)) *
          2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + (k : ℤ)) + 512).toNat))
    · rw [hpB2, hpB1, Nat.add_assoc]
      exact congrArg (pB + ·) (hsplit fun k =>
        stripPtVA x1p x2p r2 (q0 + (k : ℤ) + dq) *
          2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq (q0 + (k : ℤ)) + 512).toNat))

private theorem stripRowF_spec (x1p x2p bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (r r2 : ℕ) (dq q0 : ℤ) (z1 z2 n : ℕ) (hz1 : q0 = -(z1 : ℤ)) (hz2 : q0 + dq = -(z2 : ℤ))
    (pA pB : ℕ) (ok : Bool)
    (hok : (stripRowF x2p (512 * bw) bw bkFlip
      (getP x1p (k1B r)) (cW1 * k1B r) (getP x1p (k1B (r + 72))) (cW1 * k1B (r + 72))
      (getP x1p (k1B (absD r 72))) (cW1 * k1B (absD r 72)) (getP x1p (k1B (absD r 144))) (cW1 * k1B (absD r 144))
      (getP x1p (k1B r2)) (cW1 * k1B r2) (getP x1p (k1B (r2 + 72))) (cW1 * k1B (r2 + 72))
      (getP x1p (k1B (absD r2 72))) (cW1 * k1B (absD r2 72)) (getP x1p (k1B (absD r2 144))) (cW1 * k1B (absD r2 144))
      z1 z2 n pA pB ok).2.2 = true) :
    let st := stripRowF x2p (512 * bw) bw bkFlip
      (getP x1p (k1B r)) (cW1 * k1B r) (getP x1p (k1B (r + 72))) (cW1 * k1B (r + 72))
      (getP x1p (k1B (absD r 72))) (cW1 * k1B (absD r 72)) (getP x1p (k1B (absD r 144))) (cW1 * k1B (absD r 144))
      (getP x1p (k1B r2)) (cW1 * k1B r2) (getP x1p (k1B (r2 + 72))) (cW1 * k1B (r2 + 72))
      (getP x1p (k1B (absD r2 72))) (cW1 * k1B (absD r2 72)) (getP x1p (k1B (absD r2 144))) (cW1 * k1B (absD r2 144))
      z1 z2 n pA pB ok
    ok = true ∧
    (∀ q ∈ Finset.Ico q0 (q0 + (n : ℤ)),
      let bk := stripPtBk (bw : ℤ) bkFlip r r2 dq q;
      -512 ≤ bk ∧ bk < 512 ∧
      (cDInfAB r q).2 ≤ 600 ∧ (cDInfAB r2 (q + dq)).2 ≤ 600) ∧
    st.1 = pA + ∑ q ∈ Finset.Ico q0 (q0 + (n : ℤ)),
      stripPtVA x1p x2p r q * 2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq q + 512).toNat) ∧
    st.2.1 = pB + ∑ q ∈ Finset.Ico q0 (q0 + (n : ℤ)),
      stripPtVA x1p x2p r2 (q + dq) * 2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq q + 512).toNat) := by
  intro st
  dsimp only [st, stripRowF] at hok ⊢
  rw [let3s_eq] at hok ⊢
  rcases h1 : stripBlkF x2p (512 * bw) bw bkFlip
      (getP x1p (k1B r)) (cW1 * k1B r) (getP x1p (k1B (r + 72))) (cW1 * k1B (r + 72))
      (getP x1p (k1B (absD r 72))) (cW1 * k1B (absD r 72)) (getP x1p (k1B (absD r 144))) (cW1 * k1B (absD r 144))
      (getP x1p (k1B r2)) (cW1 * k1B r2) (getP x1p (k1B (r2 + 72))) (cW1 * k1B (r2 + 72))
      (getP x1p (k1B (absD r2 72))) (cW1 * k1B (absD r2 72)) (getP x1p (k1B (absD r2 144))) (cW1 * k1B (absD r2 144))
      z1 z2 (n / 64) 0 pA pB ok with ⟨pA1, pB1, ok1⟩
  rw [h1] at hok; dsimp only at hok ⊢
  rcases stripStepF_spec x1p x2p bw hbw bkFlip r r2 dq q0 z1 z2 hz1 hz2 (n % 64) (64 * (n / 64)) pA1 pB1 ok1 hok with
    ⟨hok1, hbd2, hpA2, hpB2⟩
  have hb1 := stripBlkF_spec x1p x2p bw hbw bkFlip r r2 dq q0 z1 z2 hz1 hz2 (n / 64) 0 pA pB ok
  rw [h1] at hb1; dsimp only at hb1
  rcases hb1 hok1 with ⟨hok0, hbd1, hpA1, hpB1⟩
  have hsum_bij : ∀ f : ℤ → ℕ,
      (∑ j ∈ Finset.range (64 * (n / 64)), f (q0 + ((0 + j : ℕ) : ℤ))) +
        ∑ j ∈ Finset.range (n % 64), f (q0 + ((64 * (n / 64) + j : ℕ) : ℤ)) =
      ∑ q ∈ Finset.Ico q0 (q0 + (n : ℤ)), f q := by
    intro f
    have hcomb : (∑ j ∈ Finset.range (64 * (n / 64)), f (q0 + ((0 + j : ℕ) : ℤ))) +
        ∑ j ∈ Finset.range (n % 64), f (q0 + ((64 * (n / 64) + j : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range n, f (q0 + (j : ℤ)) := by
      have hn : n = 64 * (n / 64) + n % 64 := by omega
      conv_rhs => rw [hn]
      rw [Finset.sum_range_add]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ => by simp)
        (Finset.sum_congr rfl fun j _ => rfl)
    rw [hcomb]
    refine Finset.sum_bij (fun j _ => q0 + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j1 _ j2 _ heq; omega
    · intro q hq; rw [Finset.mem_Ico] at hq
      exact ⟨(q - q0).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  refine ⟨hok0, ?_, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_Ico] at hq
    set j := (q - q0).toNat
    have hj : j < n := by omega
    have hqj : q = q0 + (j : ℤ) := by omega
    rw [hqj]
    by_cases hlt : j < 64 * (n / 64)
    · simpa [Nat.zero_add] using hbd1 j hlt
    · have hq2 : q0 + (j : ℤ) = q0 + ((64 * (n / 64) + (j - 64 * (n / 64)) : ℕ) : ℤ) := by omega
      rw [hq2]; exact hbd2 (j - 64 * (n / 64)) (by omega)
  · rw [hpA2, hpA1, Nat.add_assoc]
    exact congrArg (pA + ·) (hsum_bij fun q =>
      stripPtVA x1p x2p r q * 2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq q + 512).toNat))
  · rw [hpB2, hpB1, Nat.add_assoc]
    exact congrArg (pB + ·) (hsum_bij fun q =>
      stripPtVA x1p x2p r2 (q + dq) * 2 ^ (128 * (stripPtBk (bw : ℤ) bkFlip r r2 dq q + 512).toNat))

private def stripBkHi (sr : ℕ) (sq bw : ℤ) (bkFlip : Bool) (r : ℕ) : ℤ :=
  let d := cDHiIntercept r - cDHiIntercept (shiftR2 sr r) - (paramW2 : ℤ) * shiftDQ sr sq r
  (if bkFlip then -d else d) / bw

private def stripBkLo (sr : ℕ) (sq bw : ℤ) (bkFlip : Bool) (r : ℕ) : ℤ :=
  let d := cDLoIntercept r - cDLoIntercept (shiftR2 sr r) + (paramW2 : ℤ) * shiftDQ sr sq r
  (if bkFlip then -d else d) / bw

private def stripRowA (x1p x2p inv1mx2 : ℕ) (sr : ℕ) (sq Qlo Qhi bw : ℤ) (bkFlip : Bool) (r i : ℕ) : ℕ :=
  let bkOf := fun q => stripPtBk bw bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q
  let hi1 := cDHiInterceptAB r
  let lo1 := cDLoInterceptAB r
  let vaHi := mulHi (getP x1p hi1.1) (mulHi (getP x2p (Qhi + hi1.2).toNat) inv1mx2)
  let vaLo := mulHi (getP x1p lo1.1) (mulHi (getP x2p (Qlo + lo1.2).toNat) inv1mx2)
  (∑ q ∈ (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q => (bkOf q + 512).toNat = i),
    stripPtVA x1p x2p r q) +
  (if (stripBkHi sr sq bw bkFlip r + 512).toNat = i then vaHi else 0) +
  (if (stripBkLo sr sq bw bkFlip r + 512).toNat = i then vaLo else 0)

private def stripRowB (x1p x2p inv1mx2 : ℕ) (sr : ℕ) (sq Qlo Qhi bw : ℤ) (bkFlip : Bool) (r i : ℕ) : ℕ :=
  let r2 := shiftR2 sr r
  let dq := shiftDQ sr sq r
  let bkOf := fun q => stripPtBk bw bkFlip r r2 dq q
  let hi2 := cDHiInterceptAB r2
  let lo2 := cDLoInterceptAB r2
  let vbHi := mulHi (getP x1p hi2.1) (mulHi (getP x2p (Qhi + dq + hi2.2).toNat) inv1mx2)
  let vbLo := mulHi (getP x1p lo2.1) (mulHi (getP x2p (Qlo - dq + lo2.2).toNat) inv1mx2)
  (∑ q ∈ (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q => (bkOf q + 512).toNat = i),
    stripPtVA x1p x2p r2 (q + dq)) +
  (if (stripBkHi sr sq bw bkFlip r + 512).toNat = i then vbHi else 0) +
  (if (stripBkLo sr sq bw bkFlip r + 512).toNat = i then vbLo else 0)

private def StripRowOk (sr : ℕ) (sq Qlo Qhi bw : ℤ) (bkFlip : Bool) (r : ℕ) : Prop :=
  let r2 := shiftR2 sr r
  let dq := shiftDQ sr sq r
  (∀ q ∈ Finset.Icc (-Qlo + 1) (Qhi - 1),
    let bk := stripPtBk bw bkFlip r r2 dq q;
    -512 ≤ bk ∧ bk < 512 ∧
    (cDInfAB r q).2 ≤ 600 ∧ (cDInfAB r2 (q + dq)).2 ≤ 600) ∧
  (-512 ≤ stripBkHi sr sq bw bkFlip r ∧ stripBkHi sr sq bw bkFlip r < 512 ∧
    (cDHiInterceptAB r).1 ≤ 220 ∧ 0 ≤ Qhi + (cDHiInterceptAB r).2 ∧ Qhi + (cDHiInterceptAB r).2 ≤ 600 ∧
    (cDHiInterceptAB r2).1 ≤ 220 ∧ 0 ≤ Qhi + dq + (cDHiInterceptAB r2).2 ∧ Qhi + dq + (cDHiInterceptAB r2).2 ≤ 600) ∧
  (-512 ≤ stripBkLo sr sq bw bkFlip r ∧ stripBkLo sr sq bw bkFlip r < 512 ∧
    (cDLoInterceptAB r).1 ≤ 220 ∧ 0 ≤ Qlo + (cDLoInterceptAB r).2 ∧ Qlo + (cDLoInterceptAB r).2 ≤ 600 ∧
    (cDLoInterceptAB r2).1 ≤ 220 ∧ 0 ≤ Qlo - dq + (cDLoInterceptAB r2).2 ∧ Qlo - dq + (cDLoInterceptAB r2).2 ≤ 600)

private theorem stripChunkF_spec (x1p x2p inv1mx2 : ℕ) (sr : ℕ) (sq Qlo Qhi : ℤ)
    (hQhi1 : 155 ≤ Qhi) (hQlo1 : 155 ≤ Qlo) (hQlo2 : 155 ≤ Qlo - (sq + 71))
    (bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool) :
    ∀ rem r0 a0 b0 ok0,
      let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip rem r0 a0 b0 ok0
      st.2.2 = true →
      ok0 = true ∧
      (∀ r ∈ Finset.Ico r0 (r0 + rem), StripRowOk sr sq Qlo Qhi (bw : ℤ) bkFlip r) ∧
      st.1 = a0 + ∑ r ∈ Finset.Ico r0 (r0 + rem), ∑ i ∈ Finset.range 1024,
        stripRowA x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i) ∧
      st.2.1 = b0 + ∑ r ∈ Finset.Ico r0 (r0 + rem), ∑ i ∈ Finset.range 1024,
        stripRowB x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i) := by
  have hlen : -Qlo + 1 + ((Qhi + Qlo - 1).toNat : ℤ) = Qhi := by omega
  have hIco_eq : Finset.Ico (-Qlo + 1) Qhi = Finset.Icc (-Qlo + 1) (Qhi - 1) := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  intro rem
  induction rem with
  | zero =>
    intro r0 a0 b0 ok0 st hok
    exact ⟨hok, fun r hr => by simp at hr,
      by simp [st, stripChunkF], by simp [st, stripChunkF]⟩
  | succ m ih =>
    intro r0 a0 b0 ok0 st hok
    dsimp only [st, stripChunkF] at hok ⊢
    rw [let3s_eq] at hok ⊢
    rcases h1 : stripOneRF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip r0 a0 b0 ok0 with ⟨a1, b1, ok1⟩
    rw [h1] at hok; dsimp only at hok ⊢
    rcases ih (r0 + 1) a1 b1 ok1 hok with ⟨hok1, hbd_rest, hpA_rest, hpB_rest⟩
    dsimp only [stripOneRF] at h1
    repeat rw [strictNat_eq] at h1
    rw [let3s_eq] at h1
    have hdq_eq : (if 72 ≤ r0 + sr then sq + 71 else sq) = shiftDQ sr sq r0 := by
      rw [shiftDQ_def]; split_ifs <;> omega
    have hr2_eq : (r0 + sr) % 72 = shiftR2 sr r0 := rfl
    rw [hdq_eq, hr2_eq] at h1
    set r2 := shiftR2 sr r0
    set dq := shiftDQ sr sq r0
    have hdq_le : dq ≤ sq + 71 := by dsimp only [dq]; rw [shiftDQ_def]; split_ifs <;> omega
    have hz1 : -Qlo + 1 = -(((Qlo - 1).toNat : ℕ) : ℤ) := by omega
    have hz2 : -Qlo + 1 + dq = -(((Qlo - 1 - dq).toNat : ℕ) : ℤ) := by omega
    rcases hq : stripRowF x2p (512 * bw) bw bkFlip
        (getP x1p (k1B r0)) (cW1 * k1B r0) (getP x1p (k1B (r0 + 72))) (cW1 * k1B (r0 + 72))
        (getP x1p (k1B (absD r0 72))) (cW1 * k1B (absD r0 72)) (getP x1p (k1B (absD r0 144))) (cW1 * k1B (absD r0 144))
        (getP x1p (k1B r2)) (cW1 * k1B r2) (getP x1p (k1B (r2 + 72))) (cW1 * k1B (r2 + 72))
        (getP x1p (k1B (absD r2 72))) (cW1 * k1B (absD r2 72)) (getP x1p (k1B (absD r2 144))) (cW1 * k1B (absD r2 144))
        (Qlo - 1).toNat (Qlo - 1 - dq).toNat (Qhi + Qlo - 1).toNat a0 b0 ok0 with ⟨qa, qb, qok⟩
    rw [hq] at h1; dsimp only at h1
    rw [cDHiIntB_eq r0, cDHiIntB_eq r2, cDLoIntB_eq r0, cDLoIntB_eq r2] at h1
    set hi1 := cDHiInterceptAB r0; set hi2 := cDHiInterceptAB r2
    set c1hi : ℤ := ((cW1 * hi1.1 : ℕ) : ℤ) + (cW2 : ℤ) * hi1.2
    set c2hi : ℤ := ((cW1 * hi2.1 : ℕ) : ℤ) + (cW2 : ℤ) * hi2.2
    set d_hi : ℤ := c1hi - c2hi - (cW2 : ℤ) * dq
    set bk_hi : ℤ := (if bkFlip then -d_hi else d_hi) / (bw : ℤ)
    set q1hi : ℤ := Qhi + hi1.2; set q2hi : ℤ := Qhi + dq + hi2.2
    set lo1 := cDLoInterceptAB r0; set lo2 := cDLoInterceptAB r2
    set c1lo : ℤ := ((cW1 * lo1.1 : ℕ) : ℤ) + (cW2 : ℤ) * lo1.2
    set c2lo : ℤ := ((cW1 * lo2.1 : ℕ) : ℤ) + (cW2 : ℤ) * lo2.2
    set d_lo : ℤ := c1lo - c2lo + (cW2 : ℤ) * dq
    set bk_lo : ℤ := (if bkFlip then -d_lo else d_lo) / (bw : ℤ)
    set q1lo : ℤ := Qlo + lo1.2; set q2lo : ℤ := Qlo - dq + lo2.2
    have hbk_hi_eq : bk_hi = stripBkHi sr sq (bw : ℤ) bkFlip r0 := by
      dsimp only [bk_hi, d_hi, c1hi, c2hi, hi1, hi2, stripBkHi, r2, dq]
      rw [cW1_eq, cW2_eq, Nat.cast_mul, Nat.cast_mul, cDHiInterceptAB_eq, cDHiInterceptAB_eq]
    have hbk_lo_eq : bk_lo = stripBkLo sr sq (bw : ℤ) bkFlip r0 := by
      dsimp only [bk_lo, d_lo, c1lo, c2lo, lo1, lo2, stripBkLo, r2, dq]
      rw [cW1_eq, cW2_eq, Nat.cast_mul, Nat.cast_mul, cDLoInterceptAB_eq, cDLoInterceptAB_eq]
    by_cases hcond :
        -512 ≤ bk_hi ∧ bk_hi < 512 ∧ hi1.1 ≤ 220 ∧ 0 ≤ q1hi ∧ q1hi ≤ 600 ∧
          hi2.1 ≤ 220 ∧ 0 ≤ q2hi ∧ q2hi ≤ 600 ∧
        -512 ≤ bk_lo ∧ bk_lo < 512 ∧ lo1.1 ≤ 220 ∧ 0 ≤ q1lo ∧ q1lo ≤ 600 ∧
          lo2.1 ≤ 220 ∧ 0 ≤ q2lo ∧ q2lo ≤ 600
    swap
    · rw [ite_eq_right hcond] at h1
      injection h1 with _ h2; injection h2 with _ h3
      exact absurd (h3.trans hok1) Bool.false_ne_true
    rw [ite_eq_left hcond] at h1
    injection h1 with ha1 h2; injection h2 with hb1 hqok_eq
    have hqok_t : qok = true := hqok_eq.trans hok1
    have hqsp := stripRowF_spec x1p x2p bw hbw bkFlip r0 r2 dq (-Qlo + 1)
      (Qlo - 1).toNat (Qlo - 1 - dq).toNat (Qhi + Qlo - 1).toNat hz1 hz2 a0 b0 ok0
      (by rw [hq]; exact hqok_t)
    rw [hq, hlen, hIco_eq] at hqsp; dsimp only at hqsp
    rcases hqsp with ⟨hok0, hbd_q, hqa, hqb⟩
    rcases hcond with ⟨hhi1, hhi2, hha1, hhq10, hhq1, hha2, hhq20, hhq2,
                       hlo1, hlo2, hla1, hlq10, hlq1, hla2, hlq20, hlq2⟩
    have hIco_r : Finset.Ico r0 (r0 + (m + 1)) = insert r0 (Finset.Ico (r0 + 1) (r0 + 1 + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hr0_not : r0 ∉ Finset.Ico (r0 + 1) (r0 + 1 + m) := by simp
    have hmaps_q : ∀ q ∈ Finset.Icc (-Qlo + 1) (Qhi - 1),
        (stripPtBk (bw : ℤ) bkFlip r0 r2 dq q + 512).toNat < 1024 := fun q hq' => by
      have := hbd_q q hq'; omega
    have hfibA := pack_sum_fiberwise (Finset.Icc (-Qlo + 1) (Qhi - 1))
      (fun q => (stripPtBk (bw : ℤ) bkFlip r0 r2 dq q + 512).toNat) (fun q => stripPtVA x1p x2p r0 q) hmaps_q
    have hfibB := pack_sum_fiberwise (Finset.Icc (-Qlo + 1) (Qhi - 1))
      (fun q => (stripPtBk (bw : ℤ) bkFlip r0 r2 dq q + 512).toNat) (fun q => stripPtVA x1p x2p r2 (q + dq)) hmaps_q
    set vaHi := mulHi (getP x1p hi1.1) (mulHi (getP x2p q1hi.toNat) inv1mx2)
    set vbHi := mulHi (getP x1p hi2.1) (mulHi (getP x2p q2hi.toNat) inv1mx2)
    set vaLo := mulHi (getP x1p lo1.1) (mulHi (getP x2p q1lo.toNat) inv1mx2)
    set vbLo := mulHi (getP x1p lo2.1) (mulHi (getP x2p q2lo.toNat) inv1mx2)
    have hsHiA := single_term_pack_sum (i0 := (stripBkHi sr sq (bw : ℤ) bkFlip r0 + 512).toNat) (v := vaHi) (by rw [← hbk_hi_eq]; omega)
    have hsLoA := single_term_pack_sum (i0 := (stripBkLo sr sq (bw : ℤ) bkFlip r0 + 512).toNat) (v := vaLo) (by rw [← hbk_lo_eq]; omega)
    have hsHiB := single_term_pack_sum (i0 := (stripBkHi sr sq (bw : ℤ) bkFlip r0 + 512).toNat) (v := vbHi) (by rw [← hbk_hi_eq]; omega)
    have hsLoB := single_term_pack_sum (i0 := (stripBkLo sr sq (bw : ℤ) bkFlip r0 + 512).toNat) (v := vbLo) (by rw [← hbk_lo_eq]; omega)
    have hrowA_p : a1 = a0 + ∑ i ∈ Finset.range 1024,
        stripRowA x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r0 i * 2 ^ (128 * i) := by
      rw [← ha1, addP_eq, addP_eq, hqa, hbk_hi_eq, hbk_lo_eq]
      rw [hfibA.1, hsHiA.1, hsLoA.1, Nat.add_assoc, Nat.add_assoc]
      refine congrArg (a0 + ·) ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [stripRowA]; rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    have hrowB_p : b1 = b0 + ∑ i ∈ Finset.range 1024,
        stripRowB x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r0 i * 2 ^ (128 * i) := by
      rw [← hb1, addP_eq, addP_eq, hqb, hbk_hi_eq, hbk_lo_eq]
      rw [hfibB.1, hsHiB.1, hsLoB.1, Nat.add_assoc, Nat.add_assoc]
      refine congrArg (b0 + ·) ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [stripRowB]; rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    refine ⟨hok0, ?_, ?_, ?_⟩
    · intro r hr
      rw [hIco_r, Finset.mem_insert] at hr
      rcases hr with rfl | hr'
      · exact ⟨hbd_q, ⟨by rw [← hbk_hi_eq]; exact hhi1, by rw [← hbk_hi_eq]; exact hhi2,
          hha1, hhq10, hhq1, hha2, hhq20, hhq2⟩,
          ⟨by rw [← hbk_lo_eq]; exact hlo1, by rw [← hbk_lo_eq]; exact hlo2,
          hla1, hlq10, hlq1, hla2, hlq20, hlq2⟩⟩
      · exact hbd_rest r hr'
    · rw [hpA_rest, hrowA_p, hIco_r, Finset.sum_insert hr0_not, Nat.add_assoc]
    · rw [hpB_rest, hrowB_p, hIco_r, Finset.sum_insert hr0_not, Nat.add_assoc]

private theorem toNat_add512_ne {a k : ℤ} (ha : -512 ≤ a) (hk : -512 ≤ k) (hne : a ≠ k) :
    (a + 512).toNat ≠ (k + 512).toNat := by omega

private theorem toNat_add512_eq_iff {a k : ℤ} (ha : -512 ≤ a) (hk : -512 ≤ k) :
    (a + 512).toNat = (k + 512).toNat ↔ a = k := by omega

private theorem stripRows72_valid {βD : ℝ} (hβ : 0 < βD) {x1p x2p inv1mx2 : ℕ}
    (hx1 : ∀ k ≤ 220, Real.exp (-βD * (paramW1 : ℝ)) ^ k ≤ (getP x1p k : ℝ) / (SC : ℝ))
    (hx2 : ∀ k ≤ 600, Real.exp (-βD * (paramW2 : ℝ)) ^ k ≤ (getP x2p k : ℝ) / (SC : ℝ))
    (hx1_le : ∀ k ≤ 220, getP x1p k ≤ SC)
    (hx2_le : ∀ k ≤ 600, getP x2p k ≤ SC)
    (hinv : 1 / (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤ (inv1mx2 : ℝ) / (SC : ℝ))
    (sr : ℕ) (hsr : sr < 72) (sq s : ℤ)
    (hs_eq : s = (sr : ℤ) * (paramA1 : ℤ) + sq * (paramB1 : ℤ))
    (Qlo Qhi : ℤ) (hQhi1 : 155 ≤ Qhi) (hQhi2 : 155 ≤ Qhi + sq)
    (hQlo1 : 155 ≤ Qlo) (hQlo2 : 155 ≤ Qlo - (sq + 71))
    (bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (hinv_bd : 72 * ((Qhi + Qlo - 1).toNat * SC + 2 * inv1mx2) < 2 ^ 128)
    {pA pB : ℕ}
    (hbd72 : ∀ r ∈ Finset.range 72, StripRowOk sr sq Qlo Qhi (bw : ℤ) bkFlip r)
    (hpA72 : pA = ∑ r ∈ Finset.range 72, ∑ i ∈ Finset.range 1024,
      stripRowA x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i))
    (hpB72 : pB = ∑ r ∈ Finset.range 72, ∑ i ∈ Finset.range 1024,
      stripRowB x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i)) :
    let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
    let bkD : ℤ → ℤ := fun d =>
      let r : ℕ := ((-d) % 72).toNat
      let q : ℤ := (d - 71 * (r : ℤ)) / 72
      let r2 := shiftR2 sr r
      let dq := shiftDQ sr sq r
      (if bkFlip then (cDInf r2 (q + dq) : ℤ) - (cDInf r q : ℤ)
       else (cDInf r q : ℤ) - (cDInf r2 (q + dq) : ℤ)) / (bw : ℤ)
    (∀ d ∈ Ds, bkD d ∈ IccBk) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
        (getP pA (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
        (getP pB (k + 512).toNat : ℝ) / (SC : ℝ)) := by
  intro Ds bkD
  have hbw_z : (0 : ℤ) < (bw : ℤ) := by exact_mod_cast hbw
  let x2 := Real.exp (-βD * (paramW2 : ℝ))
  have hx2_lt1 : x2 < 1 := by
    dsimp only [x2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith only [hβ, hw2]
  have h1mx2 : 0 < 1 - x2 := by linarith only [hx2_lt1]
  have hcard_Icc : (Finset.Icc (-Qlo + 1) (Qhi - 1)).card = (Qhi + Qlo - 1).toNat := by
    have hbij : (Finset.Icc (-Qlo + 1) (Qhi - 1)).card = (Finset.range (Qhi + Qlo - 1).toNat).card := by
      refine Finset.card_bij (fun q _ => (q - (-Qlo + 1)).toNat) ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega
      · intro q1 hq1 q2 hq2 heq; rw [Finset.mem_Icc] at hq1 hq2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨(-Qlo + 1) + (j : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
    rw [hbij, Finset.card_range]
  let fA : ℕ → ℕ := fun i => ∑ r ∈ Finset.range 72, stripRowA x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i
  let fB : ℕ → ℕ := fun i => ∑ r ∈ Finset.range 72, stripRowB x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i
  have hfA_lt : ∀ i < 1024, fA i < 2 ^ 128 := fun i _ => by
    have hrow : ∀ r ∈ Finset.range 72,
        stripRowA x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i ≤ (Qhi + Qlo - 1).toNat * SC + 2 * inv1mx2 := by
      intro r hr
      have hr72 : r < 72 := Finset.mem_range.mp hr
      rcases hbd72 r hr with ⟨hmid, hhi, hlo⟩
      dsimp only [stripRowA]
      let SfltA := (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter
        (fun q => (stripPtBk (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q + 512).toNat = i)
      have hmid_le : ∑ q ∈ SfltA, stripPtVA x1p x2p r q ≤ (Qhi + Qlo - 1).toNat * SC := by
        calc _ ≤ ∑ _q ∈ SfltA, SC := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq1 := (hmid q (Finset.mem_filter.mp hq).1).2.2.1
              exact mulHi_le_SC (hx1_le _ (cDInfAB_fst_le hr72 q)) (hx2_le _ hq1)
          _ = SfltA.card * SC := by simp only [Finset.sum_const, smul_eq_mul]
          _ ≤ (Finset.Icc (-Qlo + 1) (Qhi - 1)).card * SC :=
              Nat.mul_le_mul_right SC (Finset.card_filter_le _ _)
          _ = (Qhi + Qlo - 1).toNat * SC := by rw [hcard_Icc]
      have hhi_le : mulHi (getP x1p (cDHiInterceptAB r).1)
          (mulHi (getP x2p (Qhi + (cDHiInterceptAB r).2).toNat) inv1mx2) ≤ inv1mx2 :=
        (mulHi_le_right (hx1_le _ hhi.2.2.1)).trans (mulHi_le_right (hx2_le _ (Int.toNat_le.mpr hhi.2.2.2.2.1)))
      have hlo_le : mulHi (getP x1p (cDLoInterceptAB r).1)
          (mulHi (getP x2p (Qlo + (cDLoInterceptAB r).2).toNat) inv1mx2) ≤ inv1mx2 :=
        (mulHi_le_right (hx1_le _ hlo.2.2.1)).trans (mulHi_le_right (hx2_le _ (Int.toNat_le.mpr hlo.2.2.2.2.1)))
      have h1 : (if (stripBkHi sr sq (bw : ℤ) bkFlip r + 512).toNat = i then
          mulHi (getP x1p (cDHiInterceptAB r).1) (mulHi (getP x2p (Qhi + (cDHiInterceptAB r).2).toNat) inv1mx2)
          else 0) ≤ inv1mx2 := by split_ifs; exact hhi_le; exact Nat.zero_le _
      have h2 : (if (stripBkLo sr sq (bw : ℤ) bkFlip r + 512).toNat = i then
          mulHi (getP x1p (cDLoInterceptAB r).1) (mulHi (getP x2p (Qlo + (cDLoInterceptAB r).2).toNat) inv1mx2)
          else 0) ≤ inv1mx2 := by split_ifs; exact hlo_le; exact Nat.zero_le _
      dsimp only [SfltA] at hmid_le
      exact (Nat.add_le_add (Nat.add_le_add hmid_le h1) h2).trans_eq (by rw [Nat.add_assoc, ← two_mul])
    have hsum : fA i ≤ ∑ _r ∈ Finset.range 72, ((Qhi + Qlo - 1).toNat * SC + 2 * inv1mx2) :=
      Finset.sum_le_sum hrow
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    exact hsum.trans_lt hinv_bd
  have hfB_lt : ∀ i < 1024, fB i < 2 ^ 128 := fun i _ => by
    have hrow : ∀ r ∈ Finset.range 72,
        stripRowB x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i ≤ (Qhi + Qlo - 1).toNat * SC + 2 * inv1mx2 := by
      intro r hr
      have hr2_72 : shiftR2 sr r < 72 := Nat.mod_lt _ (by omega)
      rcases hbd72 r hr with ⟨hmid, hhi, hlo⟩
      dsimp only [stripRowB]
      let SfltB := (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter
        (fun q => (stripPtBk (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q + 512).toNat = i)
      have hmid_le : ∑ q ∈ SfltB, stripPtVA x1p x2p (shiftR2 sr r) (q + shiftDQ sr sq r) ≤ (Qhi + Qlo - 1).toNat * SC := by
        calc _ ≤ ∑ _q ∈ SfltB, SC := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq2 := (hmid q (Finset.mem_filter.mp hq).1).2.2.2
              exact mulHi_le_SC (hx1_le _ (cDInfAB_fst_le hr2_72 _)) (hx2_le _ hq2)
          _ = SfltB.card * SC := by simp only [Finset.sum_const, smul_eq_mul]
          _ ≤ (Finset.Icc (-Qlo + 1) (Qhi - 1)).card * SC :=
              Nat.mul_le_mul_right SC (Finset.card_filter_le _ _)
          _ = (Qhi + Qlo - 1).toNat * SC := by rw [hcard_Icc]
      have hhi_le : mulHi (getP x1p (cDHiInterceptAB (shiftR2 sr r)).1)
          (mulHi (getP x2p (Qhi + shiftDQ sr sq r + (cDHiInterceptAB (shiftR2 sr r)).2).toNat) inv1mx2) ≤ inv1mx2 :=
        (mulHi_le_right (hx1_le _ hhi.2.2.2.2.2.1)).trans (mulHi_le_right (hx2_le _ (Int.toNat_le.mpr hhi.2.2.2.2.2.2.2)))
      have hlo_le : mulHi (getP x1p (cDLoInterceptAB (shiftR2 sr r)).1)
          (mulHi (getP x2p (Qlo - shiftDQ sr sq r + (cDLoInterceptAB (shiftR2 sr r)).2).toNat) inv1mx2) ≤ inv1mx2 :=
        (mulHi_le_right (hx1_le _ hlo.2.2.2.2.2.1)).trans (mulHi_le_right (hx2_le _ (Int.toNat_le.mpr hlo.2.2.2.2.2.2.2)))
      have h1 : (if (stripBkHi sr sq (bw : ℤ) bkFlip r + 512).toNat = i then
          mulHi (getP x1p (cDHiInterceptAB (shiftR2 sr r)).1)
            (mulHi (getP x2p (Qhi + shiftDQ sr sq r + (cDHiInterceptAB (shiftR2 sr r)).2).toNat) inv1mx2)
          else 0) ≤ inv1mx2 := by split_ifs; exact hhi_le; exact Nat.zero_le _
      have h2 : (if (stripBkLo sr sq (bw : ℤ) bkFlip r + 512).toNat = i then
          mulHi (getP x1p (cDLoInterceptAB (shiftR2 sr r)).1)
            (mulHi (getP x2p (Qlo - shiftDQ sr sq r + (cDLoInterceptAB (shiftR2 sr r)).2).toNat) inv1mx2)
          else 0) ≤ inv1mx2 := by split_ifs; exact hlo_le; exact Nat.zero_le _
      dsimp only [SfltB] at hmid_le
      exact (Nat.add_le_add (Nat.add_le_add hmid_le h1) h2).trans_eq (by rw [Nat.add_assoc, ← two_mul])
    have hsum : fB i ≤ ∑ _r ∈ Finset.range 72, ((Qhi + Qlo - 1).toNat * SC + 2 * inv1mx2) :=
      Finset.sum_le_sum hrow
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    exact hsum.trans_lt hinv_bd
  have hpA_pack : pA = ∑ i ∈ Finset.range 1024, fA i * 2 ^ (128 * i) := by
    rw [hpA72, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hpB_pack : pB = ∑ i ∈ Finset.range 1024, fB i * 2 ^ (128 * i) := by
    rw [hpB72, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hgetA := getP_of_pack_sum_bound hpA_pack hfA_lt
  have hgetB := getP_of_pack_sum_bound hpB_pack hfB_lt
  refine ⟨?_, ?_, ?_⟩
  · intro d _
    let r : ℕ := ((-d) % 72).toNat
    let q : ℤ := (d - 71 * (r : ℤ)) / 72
    have hr72 : r < 72 := by
      have := Int.emod_nonneg (-d) (by omega : (72 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (-d) (by omega : (0 : ℤ) < 72)
      dsimp only [r]; omega
    rcases hbd72 r (Finset.mem_range.mpr hr72) with ⟨hmid, hhi, hlo⟩
    have hdq_ge : sq ≤ shiftDQ sr sq r := by rw [shiftDQ_def]; split_ifs <;> omega
    have hdq_le : shiftDQ sr sq r ≤ sq + 71 := by rw [shiftDQ_def]; split_ifs <;> omega
    rw [mem_IccBk_iff]
    by_cases h1 : Qhi ≤ q
    · have heq : bkD d = stripBkHi sr sq (bw : ℤ) bkFlip r := by
        dsimp only [bkD, stripBkHi]
        rw [cDInf_eq_upper (by omega : 155 ≤ q), cDInf_eq_upper (by omega : 155 ≤ q + shiftDQ sr sq r)]
        cases bkFlip <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> exact congrArg (· / (bw : ℤ)) (by ring)
      rw [heq]; exact ⟨hhi.1, Int.le_sub_one_of_lt hhi.2.1⟩
    · by_cases h2 : q ≤ -Qlo
      · have heq : bkD d = stripBkLo sr sq (bw : ℤ) bkFlip r := by
          dsimp only [bkD, stripBkLo]
          rw [cDInf_eq_lower (by omega : q ≤ -155), cDInf_eq_lower (by omega : q + shiftDQ sr sq r ≤ -155)]
          cases bkFlip <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> exact congrArg (· / (bw : ℤ)) (by ring)
        rw [heq]; exact ⟨hlo.1, Int.le_sub_one_of_lt hlo.2.1⟩
      · have hq := hmid q (Finset.mem_Icc.mpr (by omega))
        have hbk_eq : bkD d = stripPtBk (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q :=
          (stripPtBk_eq (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q).symm
        rw [hbk_eq]; exact ⟨hq.1, Int.le_sub_one_of_lt hq.2.1⟩
  · intro k hk
    rcases mem_IccBk_iff.mp hk with ⟨hk1, hk2⟩
    have hsb := strip_bucket_upper_bound hβ sr hsr sq s (by rw [hs_eq]; ring) Qlo Qhi hQhi1 hQhi2 hQlo1 (by omega) (bw : ℤ) hbw_z bkFlip false k
    simp only [Bool.false_eq_true, ite_false] at hsb
    rw [range72_def] at hsb
    refine hsb.trans ?_
    rw [hgetA (k + 512).toNat (by omega)]
    dsimp only [fA]
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr72 : r < 72 := Finset.mem_range.mp hr
    rcases hbd72 r hr with ⟨hmid, hhi, hlo⟩
    dsimp only [stripRowA]; simp only [Nat.cast_add, add_div]
    have hmid_le : ∑ q ∈ (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
          (if bkFlip then (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ) - (cDInf r q : ℤ)
           else (cDInf r q : ℤ) - (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ)) / (bw : ℤ) = k),
          Real.exp (-βD * (cDInf r q : ℝ)) ≤
        ((∑ q ∈ (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
            (stripPtBk (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q + 512).toNat = (k + 512).toNat),
          stripPtVA x1p x2p r q : ℕ) : ℝ) / (SC : ℝ) := by
      have hflt : (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
            (if bkFlip then (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ) - (cDInf r q : ℤ)
             else (cDInf r q : ℤ) - (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ)) / (bw : ℤ) = k) =
          (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
            (stripPtBk (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q + 512).toNat = (k + 512).toNat) := by
        refine Finset.filter_congr fun q hq => ?_
        have hqbd := hmid q hq
        rw [← stripPtBk_eq (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q]
        exact (toNat_add512_eq_iff hqbd.1 hk1).symm
      rw [hflt, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqbd := hmid q (Finset.mem_filter.mp hq).1
      rw [← cDInfAB_eq r q]
      exact exp_w1w2_le_mulHi hx1 hx2 (cDInfAB_fst_le hr72 q) hqbd.2.2.1
    have hhi_le : (if stripBkHi sr sq (bw : ℤ) bkFlip r = k then
          Real.exp (-βD * ((cDHiIntercept r + (paramW2 : ℤ) * Qhi : ℤ) : ℝ)) / (1 - x2) else 0) ≤
        ((if (stripBkHi sr sq (bw : ℤ) bkFlip r + 512).toNat = (k + 512).toNat then
            mulHi (getP x1p (cDHiInterceptAB r).1) (mulHi (getP x2p (Qhi + (cDHiInterceptAB r).2).toNat) inv1mx2)
          else 0 : ℕ) : ℝ) / (SC : ℝ) := by
      by_cases h : stripBkHi sr sq (bw : ℤ) bkFlip r = k
      · simp only [h, ite_true]
        have hce : cDHiIntercept r + (paramW2 : ℤ) * Qhi =
            (paramW1 * (cDHiInterceptAB r).1 : ℤ) + (paramW2 : ℤ) * (Qhi + (cDHiInterceptAB r).2) := by
          rw [← cDHiInterceptAB_eq r]; ring
        rw [hce]; exact exp_tail_le_mulHi hx1 hx2 hinv h1mx2 hhi.2.2.1 hhi.2.2.2.1 hhi.2.2.2.2.1
      · have hnei : (stripBkHi sr sq (bw : ℤ) bkFlip r + 512).toNat ≠ (k + 512).toNat :=
          toNat_add512_ne hhi.1 hk1 h
        simp only [h, hnei, ite_false, Nat.cast_zero, zero_div, le_refl]
    have hlo_le : (if stripBkLo sr sq (bw : ℤ) bkFlip r = k then
          Real.exp (-βD * ((cDLoIntercept r + (paramW2 : ℤ) * Qlo : ℤ) : ℝ)) / (1 - x2) else 0) ≤
        ((if (stripBkLo sr sq (bw : ℤ) bkFlip r + 512).toNat = (k + 512).toNat then
            mulHi (getP x1p (cDLoInterceptAB r).1) (mulHi (getP x2p (Qlo + (cDLoInterceptAB r).2).toNat) inv1mx2)
          else 0 : ℕ) : ℝ) / (SC : ℝ) := by
      by_cases h : stripBkLo sr sq (bw : ℤ) bkFlip r = k
      · simp only [h, ite_true]
        have hce : cDLoIntercept r + (paramW2 : ℤ) * Qlo =
            (paramW1 * (cDLoInterceptAB r).1 : ℤ) + (paramW2 : ℤ) * (Qlo + (cDLoInterceptAB r).2) := by
          rw [← cDLoInterceptAB_eq r]; ring
        rw [hce]; exact exp_tail_le_mulHi hx1 hx2 hinv h1mx2 hlo.2.2.1 hlo.2.2.2.1 hlo.2.2.2.2.1
      · have hnei : (stripBkLo sr sq (bw : ℤ) bkFlip r + 512).toNat ≠ (k + 512).toNat :=
          toNat_add512_ne hlo.1 hk1 h
        simp only [h, hnei, ite_false, Nat.cast_zero, zero_div, le_refl]
    exact add_le_add (add_le_add hmid_le hhi_le) hlo_le
  · intro k hk
    rcases mem_IccBk_iff.mp hk with ⟨hk1, hk2⟩
    have hsb := strip_bucket_upper_bound hβ sr hsr sq s (by rw [hs_eq]; ring) Qlo Qhi hQhi1 hQhi2 hQlo1 (by omega) (bw : ℤ) hbw_z bkFlip true k
    simp only [ite_true] at hsb
    rw [range72_def] at hsb
    refine hsb.trans ?_
    rw [hgetB (k + 512).toNat (by omega)]
    dsimp only [fB]
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr2_72 : shiftR2 sr r < 72 := Nat.mod_lt _ (by omega)
    rcases hbd72 r hr with ⟨hmid, hhi, hlo⟩
    dsimp only [stripRowB]; simp only [Nat.cast_add, add_div]
    have hmid_le : ∑ q ∈ (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
          (if bkFlip then (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ) - (cDInf r q : ℤ)
           else (cDInf r q : ℤ) - (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ)) / (bw : ℤ) = k),
          Real.exp (-βD * (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℝ)) ≤
        ((∑ q ∈ (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
            (stripPtBk (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q + 512).toNat = (k + 512).toNat),
          stripPtVA x1p x2p (shiftR2 sr r) (q + shiftDQ sr sq r) : ℕ) : ℝ) / (SC : ℝ) := by
      have hflt : (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
            (if bkFlip then (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ) - (cDInf r q : ℤ)
             else (cDInf r q : ℤ) - (cDInf (shiftR2 sr r) (q + shiftDQ sr sq r) : ℤ)) / (bw : ℤ) = k) =
          (Finset.Icc (-Qlo + 1) (Qhi - 1)).filter (fun q =>
            (stripPtBk (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q + 512).toNat = (k + 512).toNat) := by
        refine Finset.filter_congr fun q hq => ?_
        have hqbd := hmid q hq
        rw [← stripPtBk_eq (bw : ℤ) bkFlip r (shiftR2 sr r) (shiftDQ sr sq r) q]
        exact (toNat_add512_eq_iff hqbd.1 hk1).symm
      rw [hflt, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqbd := hmid q (Finset.mem_filter.mp hq).1
      rw [← cDInfAB_eq (shiftR2 sr r) (q + shiftDQ sr sq r)]
      exact exp_w1w2_le_mulHi hx1 hx2 (cDInfAB_fst_le hr2_72 _) hqbd.2.2.2
    have hhi_le : (if stripBkHi sr sq (bw : ℤ) bkFlip r = k then
          Real.exp (-βD * ((cDHiIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qhi + shiftDQ sr sq r) : ℤ) : ℝ)) / (1 - x2) else 0) ≤
        ((if (stripBkHi sr sq (bw : ℤ) bkFlip r + 512).toNat = (k + 512).toNat then
            mulHi (getP x1p (cDHiInterceptAB (shiftR2 sr r)).1)
              (mulHi (getP x2p (Qhi + shiftDQ sr sq r + (cDHiInterceptAB (shiftR2 sr r)).2).toNat) inv1mx2)
          else 0 : ℕ) : ℝ) / (SC : ℝ) := by
      by_cases h : stripBkHi sr sq (bw : ℤ) bkFlip r = k
      · simp only [h, ite_true]
        have hce : cDHiIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qhi + shiftDQ sr sq r) =
            (paramW1 * (cDHiInterceptAB (shiftR2 sr r)).1 : ℤ) +
            (paramW2 : ℤ) * (Qhi + shiftDQ sr sq r + (cDHiInterceptAB (shiftR2 sr r)).2) := by
          rw [← cDHiInterceptAB_eq (shiftR2 sr r)]; ring
        rw [hce]; exact exp_tail_le_mulHi hx1 hx2 hinv h1mx2 hhi.2.2.2.2.2.1 hhi.2.2.2.2.2.2.1 hhi.2.2.2.2.2.2.2
      · have hnei : (stripBkHi sr sq (bw : ℤ) bkFlip r + 512).toNat ≠ (k + 512).toNat :=
          toNat_add512_ne hhi.1 hk1 h
        simp only [h, hnei, ite_false, Nat.cast_zero, zero_div, le_refl]
    have hlo_le : (if stripBkLo sr sq (bw : ℤ) bkFlip r = k then
          Real.exp (-βD * ((cDLoIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qlo - shiftDQ sr sq r) : ℤ) : ℝ)) / (1 - x2) else 0) ≤
        ((if (stripBkLo sr sq (bw : ℤ) bkFlip r + 512).toNat = (k + 512).toNat then
            mulHi (getP x1p (cDLoInterceptAB (shiftR2 sr r)).1)
              (mulHi (getP x2p (Qlo - shiftDQ sr sq r + (cDLoInterceptAB (shiftR2 sr r)).2).toNat) inv1mx2)
          else 0 : ℕ) : ℝ) / (SC : ℝ) := by
      by_cases h : stripBkLo sr sq (bw : ℤ) bkFlip r = k
      · simp only [h, ite_true]
        have hce : cDLoIntercept (shiftR2 sr r) + (paramW2 : ℤ) * (Qlo - shiftDQ sr sq r) =
            (paramW1 * (cDLoInterceptAB (shiftR2 sr r)).1 : ℤ) +
            (paramW2 : ℤ) * (Qlo - shiftDQ sr sq r + (cDLoInterceptAB (shiftR2 sr r)).2) := by
          rw [← cDLoInterceptAB_eq (shiftR2 sr r)]; ring
        rw [hce]; exact exp_tail_le_mulHi hx1 hx2 hinv h1mx2 hlo.2.2.2.2.2.1 hlo.2.2.2.2.2.2.1 hlo.2.2.2.2.2.2.2
      · have hnei : (stripBkLo sr sq (bw : ℤ) bkFlip r + 512).toNat ≠ (k + 512).toNat :=
          toNat_add512_ne hlo.1 hk1 h
        simp only [h, hnei, ite_false, Nat.cast_zero, zero_div, le_refl]
    exact add_le_add (add_le_add hmid_le hhi_le) hlo_le

private theorem buildStripFrom4Chunks_aux {βD : ℝ} (hβ : 0 < βD) (x1p x2p inv1mx2 : ℕ)
    (hx1 : ∀ k ≤ 220, Real.exp (-βD * (paramW1 : ℝ)) ^ k ≤ (getP x1p k : ℝ) / (SC : ℝ))
    (hx2 : ∀ k ≤ 600, Real.exp (-βD * (paramW2 : ℝ)) ^ k ≤ (getP x2p k : ℝ) / (SC : ℝ))
    (hx1_le : ∀ k ≤ 220, getP x1p k ≤ SC)
    (hx2_le : ∀ k ≤ 600, getP x2p k ≤ SC)
    (hinv : 1 / (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤ (inv1mx2 : ℝ) / (SC : ℝ))
    (sr : ℕ) (hsr : sr < 72) (sq s : ℤ)
    (hs_eq : s = (sr : ℤ) * (paramA1 : ℤ) + sq * (paramB1 : ℤ))
    (Qlo Qhi : ℤ) (hQhi1 : 155 ≤ Qhi) (hQhi2 : 155 ≤ Qhi + sq)
    (hQlo1 : 155 ≤ Qlo) (hQlo2 : 155 ≤ Qlo - (sq + 71))
    (bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (hinv_bd : 72 * ((Qhi + Qlo - 1).toNat * SC + 2 * inv1mx2) < 2 ^ 128)
    {pA0 pB0 pA1 pB1 pA2 pB2 pA3 pB3 : ℕ}
    (hc0 : let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip 18 0 0 0 true; st.2.2 = true ∧ st.1 = pA0 ∧ st.2.1 = pB0)
    (hc1 : let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip 18 18 0 0 true; st.2.2 = true ∧ st.1 = pA1 ∧ st.2.1 = pB1)
    (hc2 : let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip 18 36 0 0 true; st.2.2 = true ∧ st.1 = pA2 ∧ st.2.1 = pB2)
    (hc3 : let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip 18 54 0 0 true; st.2.2 = true ∧ st.1 = pA3 ∧ st.2.1 = pB3) :
    let pA := pA0 + pA1 + pA2 + pA3
    let pB := pB0 + pB1 + pB2 + pB3
    let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
    let bkD : ℤ → ℤ := fun d =>
      let r : ℕ := ((-d) % 72).toNat
      let q : ℤ := (d - 71 * (r : ℤ)) / 72
      let r2 := shiftR2 sr r
      let dq := shiftDQ sr sq r
      (if bkFlip then (cDInf r2 (q + dq) : ℤ) - (cDInf r q : ℤ)
       else (cDInf r q : ℤ) - (cDInf r2 (q + dq) : ℤ)) / (bw : ℤ)
    (∀ d ∈ Ds, bkD d ∈ IccBk) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
        (getP pA (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
        (getP pB (k + 512).toNat : ℝ) / (SC : ℝ)) := by
  rcases hc0 with ⟨hok0, hA0, hB0⟩
  rcases hc1 with ⟨hok1, hA1, hB1⟩
  rcases hc2 with ⟨hok2, hA2, hB2⟩
  rcases hc3 with ⟨hok3, hA3, hB3⟩
  rcases stripChunkF_spec x1p x2p inv1mx2 sr sq Qlo Qhi hQhi1 hQlo1 hQlo2 bw hbw bkFlip 18 0 0 0 true hok0 with ⟨_, hb0, hpA0, hpB0⟩
  rcases stripChunkF_spec x1p x2p inv1mx2 sr sq Qlo Qhi hQhi1 hQlo1 hQlo2 bw hbw bkFlip 18 18 0 0 true hok1 with ⟨_, hb1, hpA1, hpB1⟩
  rcases stripChunkF_spec x1p x2p inv1mx2 sr sq Qlo Qhi hQhi1 hQlo1 hQlo2 bw hbw bkFlip 18 36 0 0 true hok2 with ⟨_, hb2, hpA2, hpB2⟩
  rcases stripChunkF_spec x1p x2p inv1mx2 sr sq Qlo Qhi hQhi1 hQlo1 hQlo2 bw hbw bkFlip 18 54 0 0 true hok3 with ⟨_, hb3, hpA3, hpB3⟩
  have hpart4 : ∀ f : ℕ → ℕ,
      (∑ r ∈ Finset.Ico 0 (0 + 18), f r) + (∑ r ∈ Finset.Ico 18 (18 + 18), f r) +
      (∑ r ∈ Finset.Ico 36 (36 + 18), f r) + (∑ r ∈ Finset.Ico 54 (54 + 18), f r) =
      ∑ r ∈ Finset.range 72, f r := fun f => by
    have h0 : Finset.Ico 0 (0 + 18) = Finset.range 18 := by ext x; simp
    rw [h0, Finset.sum_range_add_sum_Ico f (by omega : 18 ≤ 36),
        Finset.sum_range_add_sum_Ico f (by omega : 36 ≤ 54),
        Finset.sum_range_add_sum_Ico f (by omega : 54 ≤ 72)]
  have hbd72 : ∀ r ∈ Finset.range 72, StripRowOk sr sq Qlo Qhi (bw : ℤ) bkFlip r := fun r hr => by
    rw [Finset.mem_range] at hr
    by_cases h1 : r < 18
    · exact hb0 r (Finset.mem_Ico.mpr (by omega))
    · by_cases h2 : r < 36
      · exact hb1 r (Finset.mem_Ico.mpr (by omega))
      · by_cases h3 : r < 54
        · exact hb2 r (Finset.mem_Ico.mpr (by omega))
        · exact hb3 r (Finset.mem_Ico.mpr (by omega))
  have hpA72 : pA0 + pA1 + pA2 + pA3 =
      ∑ r ∈ Finset.range 72, ∑ i ∈ Finset.range 1024,
        stripRowA x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i) := by
    rw [← hA0, ← hA1, ← hA2, ← hA3, hpA0, hpA1, hpA2, hpA3]
    simp only [Nat.zero_add]; exact hpart4 _
  have hpB72 : pB0 + pB1 + pB2 + pB3 =
      ∑ r ∈ Finset.range 72, ∑ i ∈ Finset.range 1024,
        stripRowB x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i) := by
    rw [← hB0, ← hB1, ← hB2, ← hB3, hpB0, hpB1, hpB2, hpB3]
    simp only [Nat.zero_add]; exact hpart4 _
  exact stripRows72_valid hβ hx1 hx2 hx1_le hx2_le hinv sr hsr sq s hs_eq Qlo Qhi hQhi1 hQhi2 hQlo1 hQlo2 bw hbw bkFlip hinv_bd hbd72 hpA72 hpB72

theorem buildStripFrom4Chunks_sound {βD : ℝ} (hβ : 0 < βD)
    (hx1 : ∀ k ≤ 220, Real.exp (-βD * (paramW1 : ℝ)) ^ k ≤ (getP (buildPowHi cX1Hi 220) k : ℝ) / (SC : ℝ))
    (hx2 : ∀ k ≤ 600, Real.exp (-βD * (paramW2 : ℝ)) ^ k ≤ (getP (buildPowHi cX2Hi 600) k : ℝ) / (SC : ℝ))
    (hinv : 1 / (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤ (cInv1mx2Hi : ℝ) / (SC : ℝ))
    (sr : ℕ) (hsr : sr < 72) (sq s : ℤ)
    (hs_eq : s = (sr : ℤ) * (paramA1 : ℤ) + sq * (paramB1 : ℤ))
    (Qlo Qhi : ℤ) (hQhi1 : 155 ≤ Qhi) (hQhi2 : 155 ≤ Qhi + sq)
    (hQlo1 : 155 ≤ Qlo) (hQlo2 : 155 ≤ Qlo - (sq + 71))
    (bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (hinv_bd : 72 * ((Qhi + Qlo - 1).toNat * SC + 2 * cInv1mx2Hi) < 2 ^ 128)
    {dA0 dB0 dA1 dB1 dA2 dB2 dA3 dB3 : List (List (ℕ × ℕ))}
    (hc0 : checkStripChunk sr sq Qlo Qhi bw bkFlip 0 18 dA0 dB0 = true)
    (hc1 : checkStripChunk sr sq Qlo Qhi bw bkFlip 18 18 dA1 dB1 = true)
    (hc2 : checkStripChunk sr sq Qlo Qhi bw bkFlip 36 18 dA2 dB2 = true)
    (hc3 : checkStripChunk sr sq Qlo Qhi bw bkFlip 54 18 dA3 dB3 = true) :
    let pA := packChunks dA0 + packChunks dA1 + packChunks dA2 + packChunks dA3
    let pB := packChunks dB0 + packChunks dB1 + packChunks dB2 + packChunks dB3
    let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
    let bkD : ℤ → ℤ := fun d =>
      let r : ℕ := ((-d) % 72).toNat
      let q : ℤ := (d - 71 * (r : ℤ)) / 72
      let r2 := shiftR2 sr r
      let dq := shiftDQ sr sq r
      (if bkFlip then (cDInf r2 (q + dq) : ℤ) - (cDInf r q : ℤ)
       else (cDInf r q : ℤ) - (cDInf r2 (q + dq) : ℤ)) / (bw : ℤ)
    (∀ d ∈ Ds, bkD d ∈ IccBk) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
        (getP pA (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
        (getP pB (k + 512).toNat : ℝ) / (SC : ℝ)) :=
  buildStripFrom4Chunks_aux hβ (buildPowHi cX1Hi 220) (buildPowHi cX2Hi 600) cInv1mx2Hi
    hx1 hx2 (buildPowHi_le_SC (by decide +kernel : cX1Hi ≤ SC) 220)
    (buildPowHi_le_SC (by decide +kernel : cX2Hi ≤ SC) 600) hinv
    sr hsr sq s hs_eq Qlo Qhi hQhi1 hQhi2 hQlo1 hQlo2 bw hbw bkFlip hinv_bd
    (checkStripChunk_sound hc0) (checkStripChunk_sound hc1)
    (checkStripChunk_sound hc2) (checkStripChunk_sound hc3)

private theorem buildStripFrom3Chunks_aux {βD : ℝ} (hβ : 0 < βD) (x1p x2p inv1mx2 : ℕ)
    (hx1 : ∀ k ≤ 220, Real.exp (-βD * (paramW1 : ℝ)) ^ k ≤ (getP x1p k : ℝ) / (SC : ℝ))
    (hx2 : ∀ k ≤ 600, Real.exp (-βD * (paramW2 : ℝ)) ^ k ≤ (getP x2p k : ℝ) / (SC : ℝ))
    (hx1_le : ∀ k ≤ 220, getP x1p k ≤ SC)
    (hx2_le : ∀ k ≤ 600, getP x2p k ≤ SC)
    (hinv : 1 / (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤ (inv1mx2 : ℝ) / (SC : ℝ))
    (sr : ℕ) (hsr : sr < 72) (sq s : ℤ)
    (hs_eq : s = (sr : ℤ) * (paramA1 : ℤ) + sq * (paramB1 : ℤ))
    (Qlo Qhi : ℤ) (hQhi1 : 155 ≤ Qhi) (hQhi2 : 155 ≤ Qhi + sq)
    (hQlo1 : 155 ≤ Qlo) (hQlo2 : 155 ≤ Qlo - (sq + 71))
    (bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (hinv_bd : 72 * ((Qhi + Qlo - 1).toNat * SC + 2 * inv1mx2) < 2 ^ 128)
    {pA0 pB0 pA1 pB1 pA2 pB2 : ℕ}
    (hc0 : let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip 24 0 0 0 true; st.2.2 = true ∧ st.1 = pA0 ∧ st.2.1 = pB0)
    (hc1 : let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip 24 24 0 0 true; st.2.2 = true ∧ st.1 = pA1 ∧ st.2.1 = pB1)
    (hc2 : let st := stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip 24 48 0 0 true; st.2.2 = true ∧ st.1 = pA2 ∧ st.2.1 = pB2) :
    let pA := pA0 + pA1 + pA2
    let pB := pB0 + pB1 + pB2
    let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
    let bkD : ℤ → ℤ := fun d =>
      let r : ℕ := ((-d) % 72).toNat
      let q : ℤ := (d - 71 * (r : ℤ)) / 72
      let r2 := shiftR2 sr r
      let dq := shiftDQ sr sq r
      (if bkFlip then (cDInf r2 (q + dq) : ℤ) - (cDInf r q : ℤ)
       else (cDInf r q : ℤ) - (cDInf r2 (q + dq) : ℤ)) / (bw : ℤ)
    (∀ d ∈ Ds, bkD d ∈ IccBk) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
        (getP pA (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
        (getP pB (k + 512).toNat : ℝ) / (SC : ℝ)) := by
  rcases hc0 with ⟨hok0, hA0, hB0⟩
  rcases hc1 with ⟨hok1, hA1, hB1⟩
  rcases hc2 with ⟨hok2, hA2, hB2⟩
  rcases stripChunkF_spec x1p x2p inv1mx2 sr sq Qlo Qhi hQhi1 hQlo1 hQlo2 bw hbw bkFlip 24 0 0 0 true hok0 with ⟨_, hb0, hpA0, hpB0⟩
  rcases stripChunkF_spec x1p x2p inv1mx2 sr sq Qlo Qhi hQhi1 hQlo1 hQlo2 bw hbw bkFlip 24 24 0 0 true hok1 with ⟨_, hb1, hpA1, hpB1⟩
  rcases stripChunkF_spec x1p x2p inv1mx2 sr sq Qlo Qhi hQhi1 hQlo1 hQlo2 bw hbw bkFlip 24 48 0 0 true hok2 with ⟨_, hb2, hpA2, hpB2⟩
  have hpart3 : ∀ f : ℕ → ℕ,
      (∑ r ∈ Finset.Ico 0 (0 + 24), f r) + (∑ r ∈ Finset.Ico 24 (24 + 24), f r) +
      (∑ r ∈ Finset.Ico 48 (48 + 24), f r) =
      ∑ r ∈ Finset.range 72, f r := fun f => by
    have h0 : Finset.Ico 0 (0 + 24) = Finset.range 24 := by ext x; simp
    rw [h0, Finset.sum_range_add_sum_Ico f (by omega : 24 ≤ 48),
        Finset.sum_range_add_sum_Ico f (by omega : 48 ≤ 72)]
  have hbd72 : ∀ r ∈ Finset.range 72, StripRowOk sr sq Qlo Qhi (bw : ℤ) bkFlip r := fun r hr => by
    rw [Finset.mem_range] at hr
    by_cases h1 : r < 24
    · exact hb0 r (Finset.mem_Ico.mpr (by omega))
    · by_cases h2 : r < 48
      · exact hb1 r (Finset.mem_Ico.mpr (by omega))
      · exact hb2 r (Finset.mem_Ico.mpr (by omega))
  have hpA72 : pA0 + pA1 + pA2 =
      ∑ r ∈ Finset.range 72, ∑ i ∈ Finset.range 1024,
        stripRowA x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i) := by
    rw [← hA0, ← hA1, ← hA2, hpA0, hpA1, hpA2]
    simp only [Nat.zero_add]; exact hpart3 _
  have hpB72 : pB0 + pB1 + pB2 =
      ∑ r ∈ Finset.range 72, ∑ i ∈ Finset.range 1024,
        stripRowB x1p x2p inv1mx2 sr sq Qlo Qhi (bw : ℤ) bkFlip r i * 2 ^ (128 * i) := by
    rw [← hB0, ← hB1, ← hB2, hpB0, hpB1, hpB2]
    simp only [Nat.zero_add]; exact hpart3 _
  exact stripRows72_valid hβ hx1 hx2 hx1_le hx2_le hinv sr hsr sq s hs_eq Qlo Qhi hQhi1 hQhi2 hQlo1 hQlo2 bw hbw bkFlip hinv_bd hbd72 hpA72 hpB72

theorem buildStripFrom3Chunks_sound {βD : ℝ} (hβ : 0 < βD)
    (hx1 : ∀ k ≤ 220, Real.exp (-βD * (paramW1 : ℝ)) ^ k ≤ (getP (buildPowHi cX1Hi 220) k : ℝ) / (SC : ℝ))
    (hx2 : ∀ k ≤ 600, Real.exp (-βD * (paramW2 : ℝ)) ^ k ≤ (getP (buildPowHi cX2Hi 600) k : ℝ) / (SC : ℝ))
    (hinv : 1 / (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤ (cInv1mx2Hi : ℝ) / (SC : ℝ))
    (sr : ℕ) (hsr : sr < 72) (sq s : ℤ)
    (hs_eq : s = (sr : ℤ) * (paramA1 : ℤ) + sq * (paramB1 : ℤ))
    (Qlo Qhi : ℤ) (hQhi1 : 155 ≤ Qhi) (hQhi2 : 155 ≤ Qhi + sq)
    (hQlo1 : 155 ≤ Qlo) (hQlo2 : 155 ≤ Qlo - (sq + 71))
    (bw : ℕ) (hbw : 0 < bw) (bkFlip : Bool)
    (hinv_bd : 72 * ((Qhi + Qlo - 1).toNat * SC + 2 * cInv1mx2Hi) < 2 ^ 128)
    {dA0 dB0 dA1 dB1 dA2 dB2 : List (List (ℕ × ℕ))}
    (hc0 : checkStripChunk sr sq Qlo Qhi bw bkFlip 0 24 dA0 dB0 = true)
    (hc1 : checkStripChunk sr sq Qlo Qhi bw bkFlip 24 24 dA1 dB1 = true)
    (hc2 : checkStripChunk sr sq Qlo Qhi bw bkFlip 48 24 dA2 dB2 = true) :
    let pA := packChunks dA0 + packChunks dA1 + packChunks dA2
    let pB := packChunks dB0 + packChunks dB1 + packChunks dB2
    let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
    let bkD : ℤ → ℤ := fun d =>
      let r : ℕ := ((-d) % 72).toNat
      let q : ℤ := (d - 71 * (r : ℤ)) / 72
      let r2 := shiftR2 sr r
      let dq := shiftDQ sr sq r
      (if bkFlip then (cDInf r2 (q + dq) : ℤ) - (cDInf r q : ℤ)
       else (cDInf r q : ℤ) - (cDInf r2 (q + dq) : ℤ)) / (bw : ℤ)
    (∀ d ∈ Ds, bkD d ∈ IccBk) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
        (getP pA (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
    (∀ k ∈ IccBk,
      ∑ d ∈ Ds.filter (fun d => bkD d = k), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
        (getP pB (k + 512).toNat : ℝ) / (SC : ℝ)) :=
  buildStripFrom3Chunks_aux hβ (buildPowHi cX1Hi 220) (buildPowHi cX2Hi 600) cInv1mx2Hi
    hx1 hx2 (buildPowHi_le_SC (by decide +kernel : cX1Hi ≤ SC) 220)
    (buildPowHi_le_SC (by decide +kernel : cX2Hi ≤ SC) 600) hinv
    sr hsr sq s hs_eq Qlo Qhi hQhi1 hQhi2 hQlo1 hQlo2 bw hbw bkFlip hinv_bd
    (checkStripChunk_sound hc0) (checkStripChunk_sound hc1) (checkStripChunk_sound hc2)


@[expose] def coarsenStep (fac p1 p2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _, pA, pB, tA, tB => (pA, pB, tA, tB)
  | rem + 1, off, pA, pB, tA, tB =>
    strictNat (getP p1 off) fun a =>
    strictNat (getP p2 off) fun b =>
    if a = 0 ∧ b = 0 then
      coarsenStep fac p1 p2 rem (off + 1) pA pB tA tB
    else
      let k' : ℤ := ((off : ℤ) - 512) / (fac : ℤ)
      let i' : ℕ := (k' + 512).toNat
      coarsenStep fac p1 p2 rem (off + 1) (addP pA i' a) (addP pB i' b) (tA + a) (tB + b)

@[expose] def coarsenBlocks (fac p1 p2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _, pA, pB, tA, tB => (pA, pB, tA, tB)
  | blk + 1, off, pA, pB, tA, tB =>
    let4s (coarsenStep fac p1 p2 64 off pA pB tA tB) fun pA' pB' tA' tB' =>
      coarsenBlocks fac p1 p2 blk (off + 64) pA' pB' tA' tB'

@[expose] def coarsenPair (fac : ℕ) (p : ℕ × ℕ) : StripRes :=
  let4s (coarsenBlocks fac p.1 p.2 16 0 0 0 0 0) fun pA pB tA tB =>
    (pA, pB, decide (tA < BASE128 ∧ tB < BASE128))

theorem coarsenPair_sound {fac : ℕ} (hfac : 1 ≤ fac) (p : ℕ × ℕ)
    (hok : (coarsenPair fac p).2.2 = true) :
    let q := coarsenPair fac p
    (∀ k' ∈ IccBk,
      ∑ k ∈ IccBk.filter (fun k => k / (fac : ℤ) = k'),
        (getP p.1 (k + 512).toNat : ℝ) / (SC : ℝ) =
      (getP q.1 (k' + 512).toNat : ℝ) / (SC : ℝ)) ∧
    (∀ k' ∈ IccBk,
      ∑ k ∈ IccBk.filter (fun k => k / (fac : ℤ) = k'),
        (getP p.2 (k + 512).toNat : ℝ) / (SC : ℝ) =
      (getP q.2.1 (k' + 512).toNat : ℝ) / (SC : ℝ)) := by
  intro q
  rcases hrun : coarsenBlocks fac p.1 p.2 16 0 0 0 0 0 with ⟨pA, pB, tA, tB⟩
  dsimp only [q, coarsenPair] at hok ⊢
  rw [let4s_eq, hrun] at hok ⊢; dsimp only at hok ⊢
  rw [decide_eq_true_eq] at hok
  rcases hok with ⟨htA_lt, htB_lt⟩
  let idxOf : ℕ → ℕ := fun i => (((i : ℤ) - 512) / (fac : ℤ) + 512).toNat
  have hdiv_bd : ∀ k : ℤ, -512 ≤ k → k < 512 → -512 ≤ k / (fac : ℤ) ∧ k / (fac : ℤ) < 512 := by
    intro k h1 h2
    have hfp : (1 : ℤ) ≤ (fac : ℤ) := by exact_mod_cast hfac
    constructor
    · rw [Int.le_ediv_iff_mul_le (by omega)]; nlinarith only [h1, hfp]
    · rw [Int.ediv_lt_iff_lt_mul (by omega)]; nlinarith only [h2, hfp]
  have hstep : ∀ rem off a0 b0 tA0 tB0,
      coarsenStep fac p.1 p.2 rem off a0 b0 tA0 tB0 =
      (a0 + ∑ j ∈ Finset.range rem, getP p.1 (off + j) * 2 ^ (128 * idxOf (off + j)),
       b0 + ∑ j ∈ Finset.range rem, getP p.2 (off + j) * 2 ^ (128 * idxOf (off + j)),
       tA0 + ∑ j ∈ Finset.range rem, getP p.1 (off + j),
       tB0 + ∑ j ∈ Finset.range rem, getP p.2 (off + j)) := by
    intro rem
    induction rem with
    | zero => intro off a0 b0 tA0 tB0; simp only [coarsenStep, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    | succ m ih =>
      intro off a0 b0 tA0 tB0
      dsimp only [coarsenStep]
      rw [strictNat_eq, strictNat_eq]
      have hsh : ∀ f : ℕ → ℕ,
          f off + ∑ j ∈ Finset.range m, f (off + 1 + j) = ∑ j ∈ Finset.range (m + 1), f (off + j) := by
        intro f
        rw [Finset.sum_range_succ']
        have hcon : ∑ j ∈ Finset.range m, f (off + 1 + j) = ∑ j ∈ Finset.range m, f (off + (j + 1)) :=
          Finset.sum_congr rfl fun j _ => congrArg f (by omega)
        rw [hcon, Nat.add_zero, Nat.add_comm]
      by_cases h0 : getP p.1 off = 0 ∧ getP p.2 off = 0
      · rw [ite_eq_left h0, ih (off + 1)]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
        · rw [← hsh (fun k => getP p.1 k * 2 ^ (128 * idxOf k)), h0.1, Nat.zero_mul, Nat.zero_add]
        · rw [← hsh (fun k => getP p.2 k * 2 ^ (128 * idxOf k)), h0.2, Nat.zero_mul, Nat.zero_add]
        · rw [← hsh (fun k => getP p.1 k), h0.1, Nat.zero_add]
        · rw [← hsh (fun k => getP p.2 k), h0.2, Nat.zero_add]
      · rw [ite_eq_right h0, ih (off + 1)]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
        · rw [addP_eq, Nat.add_assoc]; exact congrArg (a0 + ·) (hsh fun k => getP p.1 k * 2 ^ (128 * idxOf k))
        · rw [addP_eq, Nat.add_assoc]; exact congrArg (b0 + ·) (hsh fun k => getP p.2 k * 2 ^ (128 * idxOf k))
        · rw [Nat.add_assoc]; exact congrArg (tA0 + ·) (hsh fun k => getP p.1 k)
        · rw [Nat.add_assoc]; exact congrArg (tB0 + ·) (hsh fun k => getP p.2 k)
  have hblk : ∀ blk off a0 b0 tA0 tB0,
      coarsenBlocks fac p.1 p.2 blk off a0 b0 tA0 tB0 =
      (a0 + ∑ j ∈ Finset.range (64 * blk), getP p.1 (off + j) * 2 ^ (128 * idxOf (off + j)),
       b0 + ∑ j ∈ Finset.range (64 * blk), getP p.2 (off + j) * 2 ^ (128 * idxOf (off + j)),
       tA0 + ∑ j ∈ Finset.range (64 * blk), getP p.1 (off + j),
       tB0 + ∑ j ∈ Finset.range (64 * blk), getP p.2 (off + j)) := by
    intro blk
    induction blk with
    | zero => intro off a0 b0 tA0 tB0; simp only [coarsenBlocks, Nat.mul_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    | succ m ih =>
      intro off a0 b0 tA0 tB0
      dsimp only [coarsenBlocks]; rw [let4s_eq, hstep 64 off a0 b0 tA0 tB0]; dsimp only; rw [ih (off + 64)]
      have hsp : ∀ f : ℕ → ℕ,
          (∑ j ∈ Finset.range 64, f (off + j)) + ∑ j ∈ Finset.range (64 * m), f (off + 64 + j) =
          ∑ j ∈ Finset.range (64 * (m + 1)), f (off + j) := by
        intro f
        rw [show 64 * (m + 1) = 64 + 64 * m by omega, Finset.sum_range_add]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => congrArg f (by omega))
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
      · rw [Nat.add_assoc]; exact congrArg (a0 + ·) (hsp fun k => getP p.1 k * 2 ^ (128 * idxOf k))
      · rw [Nat.add_assoc]; exact congrArg (b0 + ·) (hsp fun k => getP p.2 k * 2 ^ (128 * idxOf k))
      · rw [Nat.add_assoc]; exact congrArg (tA0 + ·) (hsp fun k => getP p.1 k)
      · rw [Nat.add_assoc]; exact congrArg (tB0 + ·) (hsp fun k => getP p.2 k)
  have h16 := hblk 16 0 0 0 0 0
  rw [hrun] at h16
  injection h16 with hpA_eq h2; injection h2 with hpB_eq h3; injection h3 with htA_eq htB_eq
  simp only [Nat.zero_add] at hpA_eq hpB_eq htA_eq htB_eq
  have hmaps : ∀ i ∈ Finset.range 1024, idxOf i < 1024 := fun i hi => by
    rw [Finset.mem_range] at hi
    have := hdiv_bd ((i : ℤ) - 512) (by omega) (by omega)
    dsimp only [idxOf]; omega
  have hfibA := pack_sum_fiberwise (Finset.range 1024) idxOf (getP p.1) hmaps
  have hfibB := pack_sum_fiberwise (Finset.range 1024) idxOf (getP p.2) hmaps
  have hgetA := getP_of_pack_sum (hpA_eq.trans hfibA.1) (htA_eq.trans hfibA.2) htA_lt
  have hgetB := getP_of_pack_sum (hpB_eq.trans hfibB.1) (htB_eq.trans hfibB.2) htB_lt
  have hbij : ∀ (f : ℕ → ℕ) (k' : ℤ), k' ∈ IccBk →
      ∑ k ∈ IccBk.filter (fun k => k / (fac : ℤ) = k'), (f (k + 512).toNat : ℝ) / (SC : ℝ) =
      ((∑ i ∈ (Finset.range 1024).filter (fun i : ℕ => idxOf i = (k' + 512).toNat), f i : ℕ) : ℝ) / (SC : ℝ) := by
    intro f k' hk'
    rcases mem_IccBk_iff.mp hk' with ⟨hk1', hk2'⟩
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    refine Finset.sum_bij (fun k _ => (k + 512).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hI, hd⟩
      rcases mem_IccBk_iff.mp hI with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [idxOf]
      have : (((k + 512).toNat : ℤ) - 512) = k := by omega
      rw [this, hd]
    · intro k1 hk1 k2 hk2 heq
      rcases mem_IccBk_iff.mp (Finset.mem_filter.mp hk1).1 with ⟨_, _⟩
      rcases mem_IccBk_iff.mp (Finset.mem_filter.mp hk2).1 with ⟨_, _⟩; omega
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hR, hidx⟩
      rw [Finset.mem_range] at hR
      have hbd := hdiv_bd ((i : ℤ) - 512) (by omega) (by omega)
      dsimp only [idxOf] at hidx
      exact ⟨(i : ℤ) - 512, Finset.mem_filter.mpr ⟨mem_IccBk_iff.mpr (by omega), by omega⟩, by omega⟩
    · intro _ _; rfl
  refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
  · rcases mem_IccBk_iff.mp hk' with ⟨hk1', hk2'⟩
    rw [hbij (getP p.1) k' hk', hgetA (k' + 512).toNat (by omega)]
  · rcases mem_IccBk_iff.mp hk' with ⟨hk1', hk2'⟩
    rw [hbij (getP p.2) k' hk', hgetB (k' + 512).toNat (by omega)]

@[expose] def allZeroOutsideOne (p lo hi : ℕ) : Bool :=
  decide ((p >>> (128 * hi)) = 0 ∧ (p &&& ((1 <<< (128 * lo)) - 1)) = 0)

@[expose] def allZeroOutside (p : ℕ × ℕ) (lo hi : ℕ) : Bool :=
  allZeroOutsideOne p.1 lo hi && allZeroOutsideOne p.2 lo hi

private theorem allZeroOutsideOne_sound {p lo hi : ℕ} (h : allZeroOutsideOne p lo hi = true) :
    ∀ i < 1024, ¬ (lo ≤ i ∧ i < hi) → getP p i = 0 := by
  dsimp only [allZeroOutsideOne] at h
  rw [decide_eq_true_eq] at h
  rcases h with ⟨hhi, hlo⟩
  rw [Nat.shiftRight_eq_div_pow] at hhi
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod] at hlo
  intro i _ hnot
  rw [getP_eq_div_mod]
  by_cases hge : hi ≤ i
  · have hlt_hi : p < 2 ^ (128 * hi) := by
      by_contra hgep; push Not at hgep
      have hpos : 1 ≤ p / 2 ^ (128 * hi) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hgep)
      omega
    have hlt_i : p < 2 ^ (128 * i) := lt_of_lt_of_le hlt_hi (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hlt_i, Nat.zero_mod]
  · have hlt_lo : i < lo := by omega
    set q := p / 2 ^ (128 * lo)
    have hdiv_eq : p = 2 ^ (128 * lo) * q := by
      have hm := Nat.div_add_mod p (2 ^ (128 * lo)); rw [hlo, Nat.add_zero] at hm; exact hm.symm
    have hexp : 128 * lo = 128 * i + 128 + 128 * (lo - i - 1) := by omega
    have hfac : p = 2 ^ (128 * i) * (2 ^ 128 * (2 ^ (128 * (lo - i - 1)) * q)) := by
      rw [hdiv_eq, hexp, Nat.pow_add, Nat.pow_add]; ring
    rw [hfac, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]

theorem allZeroOutside_sound {p : ℕ × ℕ} {lo hi : ℕ}
    (h : allZeroOutside p lo hi = true) :
    ∀ i < 1024, ¬ (lo ≤ i ∧ i < hi) → getP p.1 i = 0 ∧ getP p.2 i = 0 := by
  dsimp only [allZeroOutside] at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  exact fun i hi' hnot => ⟨allZeroOutsideOne_sound h1 i hi' hnot, allZeroOutsideOne_sound h2 i hi' hnot⟩

@[expose] def convInnerStep (p2A p2B i1 a1 b1 lo2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → StripAcc
  | 0, _, pA, pB, tA, tB, ok => (pA, pB, tA, tB, ok)
  | rem + 1, off2, pA, pB, tA, tB, ok =>
    let i2 := lo2 + off2
    strictNat (getP p2A i2) fun a2 =>
    strictNat (getP p2B i2) fun b2 =>
    if a2 = 0 ∧ b2 = 0 then
      convInnerStep p2A p2B i1 a1 b1 lo2 rem (off2 + 1) pA pB tA tB ok
    else
      let k : ℤ := ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512)
      if -512 ≤ k ∧ k < 512 then
        let idx := (k + 512).toNat
        strictNat (mulHi a1 a2) fun va =>
        strictNat (mulHi b1 b2) fun vb =>
        convInnerStep p2A p2B i1 a1 b1 lo2 rem (off2 + 1)
          (addP pA idx va) (addP pB idx vb) (tA + va) (tB + vb) ok
      else
        convInnerStep p2A p2B i1 a1 b1 lo2 rem (off2 + 1) pA pB tA tB false

@[expose] def convInnerBlocks (p2A p2B i1 a1 b1 lo2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → StripAcc
  | 0, _, pA, pB, tA, tB, ok => (pA, pB, tA, tB, ok)
  | blk + 1, off2, pA, pB, tA, tB, ok =>
    let5s (convInnerStep p2A p2B i1 a1 b1 lo2 64 off2 pA pB tA tB ok) fun pA' pB' tA' tB' ok' =>
      convInnerBlocks p2A p2B i1 a1 b1 lo2 blk (off2 + 64) pA' pB' tA' tB' ok'

@[expose] def convInner (p2A p2B i1 a1 b1 lo2 n2 : ℕ) (pA pB tA tB : ℕ) (ok : Bool) : StripAcc :=
  let5s (convInnerBlocks p2A p2B i1 a1 b1 lo2 (n2 / 64) 0 pA pB tA tB ok) fun pA' pB' tA' tB' ok' =>
    convInnerStep p2A p2B i1 a1 b1 lo2 (n2 % 64) (64 * (n2 / 64)) pA' pB' tA' tB' ok'

@[expose] def convOuterStep (p1A p1B p2A p2B lo1 lo2 n2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → StripAcc
  | 0, _, pA, pB, tA, tB, ok => (pA, pB, tA, tB, ok)
  | rem + 1, off1, pA, pB, tA, tB, ok =>
    let i1 := lo1 + off1
    strictNat (getP p1A i1) fun a1 =>
    strictNat (getP p1B i1) fun b1 =>
    if a1 = 0 ∧ b1 = 0 then
      convOuterStep p1A p1B p2A p2B lo1 lo2 n2 rem (off1 + 1) pA pB tA tB ok
    else
      let5s (convInner p2A p2B i1 a1 b1 lo2 n2 pA pB tA tB ok) fun pA' pB' tA' tB' ok' =>
        convOuterStep p1A p1B p2A p2B lo1 lo2 n2 rem (off1 + 1) pA' pB' tA' tB' ok'

@[expose] def convOuterBlocks (p1A p1B p2A p2B lo1 lo2 n2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → StripAcc
  | 0, _, pA, pB, tA, tB, ok => (pA, pB, tA, tB, ok)
  | blk + 1, off1, pA, pB, tA, tB, ok =>
    let5s (convOuterStep p1A p1B p2A p2B lo1 lo2 n2 64 off1 pA pB tA tB ok) fun pA' pB' tA' tB' ok' =>
      convOuterBlocks p1A p1B p2A p2B lo1 lo2 n2 blk (off1 + 64) pA' pB' tA' tB' ok'

@[expose] def convOuter (p1A p1B p2A p2B lo1 lo2 n2 n1 : ℕ) : StripAcc :=
  let5s (convOuterBlocks p1A p1B p2A p2B lo1 lo2 n2 (n1 / 64) 0 0 0 0 0 true) fun pA' pB' tA' tB' ok' =>
    convOuterStep p1A p1B p2A p2B lo1 lo2 n2 (n1 % 64) (64 * (n1 / 64)) pA' pB' tA' tB' ok'

@[expose] def convPair (p1 p2 : ℕ × ℕ) (lo1 hi1 lo2 hi2 : ℕ) : StripRes :=
  let5s (convOuter p1.1 p1.2 p2.1 p2.2 lo1 lo2 (hi2 - lo2) (hi1 - lo1)) fun pA pB tA tB ok =>
    (pA, pB, ok && allZeroOutside p1 lo1 hi1 && allZeroOutside p2 lo2 hi2 &&
      decide (lo1 ≤ hi1 ∧ hi1 ≤ 1024 ∧ lo2 ≤ hi2 ∧ hi2 ≤ 1024 ∧ tA < BASE128 ∧ tB < BASE128))

private def convIdx (i1 i2 : ℕ) : ℕ := (((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) + 512).toNat

private theorem convInnerStep_false (p2A p2B i1 a1 b1 lo2 : ℕ) :
    ∀ rem off2 pA pB tA tB,
      (convInnerStep p2A p2B i1 a1 b1 lo2 rem off2 pA pB tA tB false).2.2.2.2 = false := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro off2 pA pB tA tB
    dsimp only [convInnerStep]
    rw [strictNat_eq, strictNat_eq]
    split_ifs
    · exact ih _ _ _ _ _
    · rw [strictNat_eq, strictNat_eq]; exact ih _ _ _ _ _
    · exact ih _ _ _ _ _

private theorem convInnerStep_spec (p2A p2B i1 a1 b1 lo2 : ℕ) :
    ∀ rem off2 pA pB tA tB ok,
      let st := convInnerStep p2A p2B i1 a1 b1 lo2 rem off2 pA pB tA tB ok
      st.2.2.2.2 = true →
      ok = true ∧
      (∀ j < rem,
        let i2 := lo2 + (off2 + j)
        (getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0) →
        -512 ≤ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) ∧ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) < 512) ∧
      st.1 = pA + ∑ j ∈ (Finset.range rem).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi a1 (getP p2A (lo2 + (off2 + j))) * 2 ^ (128 * convIdx i1 (lo2 + (off2 + j))) ∧
      st.2.1 = pB + ∑ j ∈ (Finset.range rem).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi b1 (getP p2B (lo2 + (off2 + j))) * 2 ^ (128 * convIdx i1 (lo2 + (off2 + j))) ∧
      st.2.2.1 = tA + ∑ j ∈ (Finset.range rem).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi a1 (getP p2A (lo2 + (off2 + j))) ∧
      st.2.2.2.1 = tB + ∑ j ∈ (Finset.range rem).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi b1 (getP p2B (lo2 + (off2 + j))) := by
  intro rem
  induction rem with
  | zero =>
    intro off2 pA pB tA tB ok st hok
    refine ⟨hok, fun j hj => by omega,
      by simp [st, convInnerStep], by simp [st, convInnerStep],
      by simp [st, convInnerStep], by simp [st, convInnerStep]⟩
  | succ m ih =>
    intro off2 pA pB tA tB ok st hok
    dsimp only [st, convInnerStep] at hok ⊢
    rw [strictNat_eq, strictNat_eq] at hok ⊢
    set i2 := lo2 + off2
    let nz : ℕ → Prop := fun k => getP p2A (lo2 + k) ≠ 0 ∨ getP p2B (lo2 + k) ≠ 0
    have hsum_step : ∀ (f : ℕ → ℕ),
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j => nz (off2 + j)), f (off2 + j) =
        (if nz off2 then f off2 else 0) +
        ∑ j ∈ (Finset.range m).filter (fun j => nz (off2 + 1 + j)), f (off2 + 1 + j) := by
      intro f
      rw [Finset.sum_filter, Finset.sum_range_succ', Finset.sum_filter]
      have hcon : ∑ j ∈ Finset.range m, (if nz (off2 + (j + 1)) then f (off2 + (j + 1)) else 0) =
          ∑ j ∈ Finset.range m, (if nz (off2 + 1 + j) then f (off2 + 1 + j) else 0) :=
        Finset.sum_congr rfl fun j _ => by rw [show off2 + (j + 1) = off2 + 1 + j by omega]
      simp only [Nat.add_zero]; rw [hcon, Nat.add_comm]
    by_cases h0 : getP p2A i2 = 0 ∧ getP p2B i2 = 0
    · rw [ite_eq_left h0] at hok ⊢
      rcases ih (off2 + 1) pA pB tA tB ok hok with ⟨hok0, hbd, hpA, hpB, htA, htB⟩
      have hnot_nz : ¬ nz off2 := by intro h; rcases h with h | h; exact h h0.1; exact h h0.2
      refine ⟨hok0, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj hnz
        cases j with
        | zero => exact absurd hnz hnot_nz
        | succ j' =>
          rw [show lo2 + (off2 + (j' + 1)) = lo2 + (off2 + 1 + j') by omega] at hnz ⊢
          exact hbd j' (by omega) hnz
      · rw [hpA, hsum_step (fun k => mulHi a1 (getP p2A (lo2 + k)) * 2 ^ (128 * convIdx i1 (lo2 + k))),
          ite_eq_right hnot_nz, Nat.zero_add]
      · rw [hpB, hsum_step (fun k => mulHi b1 (getP p2B (lo2 + k)) * 2 ^ (128 * convIdx i1 (lo2 + k))),
          ite_eq_right hnot_nz, Nat.zero_add]
      · rw [htA, hsum_step (fun k => mulHi a1 (getP p2A (lo2 + k))), ite_eq_right hnot_nz, Nat.zero_add]
      · rw [htB, hsum_step (fun k => mulHi b1 (getP p2B (lo2 + k))), ite_eq_right hnot_nz, Nat.zero_add]
    · rw [ite_eq_right h0] at hok ⊢
      have hnz0 : nz off2 := by
        by_contra hc; dsimp only [nz] at hc; push Not at hc; exact h0 hc
      set k : ℤ := ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512)
      by_cases hk : -512 ≤ k ∧ k < 512
      swap
      · rw [ite_eq_right hk] at hok; rw [convInnerStep_false] at hok; exact absurd hok Bool.false_ne_true
      rw [ite_eq_left hk] at hok ⊢
      rw [strictNat_eq, strictNat_eq] at hok ⊢
      rcases ih (off2 + 1) (addP pA (k + 512).toNat (mulHi a1 (getP p2A i2)))
          (addP pB (k + 512).toNat (mulHi b1 (getP p2B i2)))
          (tA + mulHi a1 (getP p2A i2)) (tB + mulHi b1 (getP p2B i2)) ok hok with
        ⟨hok0, hbd, hpA, hpB, htA, htB⟩
      refine ⟨hok0, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj hnz
        cases j with
        | zero => simpa [i2, k] using hk
        | succ j' =>
          rw [show lo2 + (off2 + (j' + 1)) = lo2 + (off2 + 1 + j') by omega] at hnz ⊢
          exact hbd j' (by omega) hnz
      · rw [hpA, addP_eq, Nat.add_assoc,
          hsum_step (fun u => mulHi a1 (getP p2A (lo2 + u)) * 2 ^ (128 * convIdx i1 (lo2 + u))),
          ite_eq_left hnz0]; rfl
      · rw [hpB, addP_eq, Nat.add_assoc,
          hsum_step (fun u => mulHi b1 (getP p2B (lo2 + u)) * 2 ^ (128 * convIdx i1 (lo2 + u))),
          ite_eq_left hnz0]; rfl
      · rw [htA, Nat.add_assoc, hsum_step (fun u => mulHi a1 (getP p2A (lo2 + u))), ite_eq_left hnz0]
      · rw [htB, Nat.add_assoc, hsum_step (fun u => mulHi b1 (getP p2B (lo2 + u))), ite_eq_left hnz0]

private theorem convInnerBlocks_spec (p2A p2B i1 a1 b1 lo2 : ℕ) :
    ∀ blk off2 pA pB tA tB ok,
      let st := convInnerBlocks p2A p2B i1 a1 b1 lo2 blk off2 pA pB tA tB ok
      st.2.2.2.2 = true →
      ok = true ∧
      (∀ j < 64 * blk,
        let i2 := lo2 + (off2 + j)
        (getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0) →
        -512 ≤ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) ∧ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) < 512) ∧
      st.1 = pA + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi a1 (getP p2A (lo2 + (off2 + j))) * 2 ^ (128 * convIdx i1 (lo2 + (off2 + j))) ∧
      st.2.1 = pB + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi b1 (getP p2B (lo2 + (off2 + j))) * 2 ^ (128 * convIdx i1 (lo2 + (off2 + j))) ∧
      st.2.2.1 = tA + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi a1 (getP p2A (lo2 + (off2 + j))) ∧
      st.2.2.2.1 = tB + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => getP p2A (lo2 + (off2 + j)) ≠ 0 ∨ getP p2B (lo2 + (off2 + j)) ≠ 0),
        mulHi b1 (getP p2B (lo2 + (off2 + j))) := by
  intro blk
  induction blk with
  | zero =>
    intro off2 pA pB tA tB ok st hok
    exact ⟨hok, fun j hj => by omega,
      by simp [st, convInnerBlocks], by simp [st, convInnerBlocks],
      by simp [st, convInnerBlocks], by simp [st, convInnerBlocks]⟩
  | succ m ih =>
    intro off2 pA pB tA tB ok st hok
    dsimp only [st, convInnerBlocks] at hok ⊢
    rw [let5s_eq] at hok ⊢
    rcases h1 : convInnerStep p2A p2B i1 a1 b1 lo2 64 off2 pA pB tA tB ok with ⟨pA1, pB1, tA1, tB1, ok1⟩
    rw [h1] at hok; dsimp only at hok ⊢
    rcases ih (off2 + 64) pA1 pB1 tA1 tB1 ok1 hok with ⟨hok1, hbd2, hpA2, hpB2, htA2, htB2⟩
    have hs1 := convInnerStep_spec p2A p2B i1 a1 b1 lo2 64 off2 pA pB tA tB ok
    rw [h1] at hs1; dsimp only at hs1
    rcases hs1 hok1 with ⟨hok0, hbd1, hpA1, hpB1, htA1, htB1⟩
    let nz : ℕ → Prop := fun k => getP p2A (lo2 + k) ≠ 0 ∨ getP p2B (lo2 + k) ≠ 0
    have hsp : ∀ f : ℕ → ℕ,
        (∑ j ∈ (Finset.range 64).filter (fun j => nz (off2 + j)), f (off2 + j)) +
        ∑ j ∈ (Finset.range (64 * m)).filter (fun j => nz (off2 + 64 + j)), f (off2 + 64 + j) =
        ∑ j ∈ (Finset.range (64 * (m + 1))).filter (fun j => nz (off2 + j)), f (off2 + j) := by
      intro f
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          show 64 * (m + 1) = 64 + 64 * m by omega, Finset.sum_range_add]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by rw [show off2 + (64 + j) = off2 + 64 + j by omega])
    refine ⟨hok0, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj hnz
      by_cases h64 : j < 64
      · exact hbd1 j h64 hnz
      · rw [show lo2 + (off2 + j) = lo2 + (off2 + 64 + (j - 64)) by omega] at hnz ⊢
        exact hbd2 (j - 64) (by omega) hnz
    · rw [hpA2, hpA1, Nat.add_assoc]
      exact congrArg (pA + ·) (hsp fun u => mulHi a1 (getP p2A (lo2 + u)) * 2 ^ (128 * convIdx i1 (lo2 + u)))
    · rw [hpB2, hpB1, Nat.add_assoc]
      exact congrArg (pB + ·) (hsp fun u => mulHi b1 (getP p2B (lo2 + u)) * 2 ^ (128 * convIdx i1 (lo2 + u)))
    · rw [htA2, htA1, Nat.add_assoc]
      exact congrArg (tA + ·) (hsp fun u => mulHi a1 (getP p2A (lo2 + u)))
    · rw [htB2, htB1, Nat.add_assoc]
      exact congrArg (tB + ·) (hsp fun u => mulHi b1 (getP p2B (lo2 + u)))

private theorem convInner_spec (p2A p2B i1 a1 b1 lo2 n2 : ℕ) (pA pB tA tB : ℕ) (ok : Bool)
    (hok : (convInner p2A p2B i1 a1 b1 lo2 n2 pA pB tA tB ok).2.2.2.2 = true) :
    let st := convInner p2A p2B i1 a1 b1 lo2 n2 pA pB tA tB ok
    ok = true ∧
    (∀ i2 ∈ Finset.Ico lo2 (lo2 + n2), (getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0) →
      -512 ≤ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) ∧ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) < 512) ∧
    st.1 = pA + ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter (fun i2 => getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0),
      mulHi a1 (getP p2A i2) * 2 ^ (128 * convIdx i1 i2) ∧
    st.2.1 = pB + ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter (fun i2 => getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0),
      mulHi b1 (getP p2B i2) * 2 ^ (128 * convIdx i1 i2) ∧
    st.2.2.1 = tA + ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter (fun i2 => getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0),
      mulHi a1 (getP p2A i2) ∧
    st.2.2.2.1 = tB + ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter (fun i2 => getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0),
      mulHi b1 (getP p2B i2) := by
  intro st
  dsimp only [st, convInner] at hok ⊢
  rw [let5s_eq] at hok ⊢
  rcases h1 : convInnerBlocks p2A p2B i1 a1 b1 lo2 (n2 / 64) 0 pA pB tA tB ok with ⟨pA1, pB1, tA1, tB1, ok1⟩
  rw [h1] at hok; dsimp only at hok ⊢
  rcases convInnerStep_spec p2A p2B i1 a1 b1 lo2 (n2 % 64) (64 * (n2 / 64)) pA1 pB1 tA1 tB1 ok1 hok with
    ⟨hok1, hbd2, hpA2, hpB2, htA2, htB2⟩
  have hb1 := convInnerBlocks_spec p2A p2B i1 a1 b1 lo2 (n2 / 64) 0 pA pB tA tB ok
  rw [h1] at hb1; dsimp only at hb1
  rcases hb1 hok1 with ⟨hok0, hbd1, hpA1, hpB1, htA1, htB1⟩
  let nz2 : ℕ → Prop := fun i2 => getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0
  have hbij : ∀ f : ℕ → ℕ,
      (∑ j ∈ (Finset.range (64 * (n2 / 64))).filter (fun j => nz2 (lo2 + (0 + j))), f (lo2 + (0 + j))) +
      ∑ j ∈ (Finset.range (n2 % 64)).filter (fun j => nz2 (lo2 + (64 * (n2 / 64) + j))), f (lo2 + (64 * (n2 / 64) + j)) =
      ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter nz2, f i2 := by
    intro f
    have hcomb : (∑ j ∈ (Finset.range (64 * (n2 / 64))).filter (fun j => nz2 (lo2 + (0 + j))), f (lo2 + (0 + j))) +
        ∑ j ∈ (Finset.range (n2 % 64)).filter (fun j => nz2 (lo2 + (64 * (n2 / 64) + j))), f (lo2 + (64 * (n2 / 64) + j)) =
        ∑ j ∈ (Finset.range n2).filter (fun j => nz2 (lo2 + j)), f (lo2 + j) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      have hn : n2 = 64 * (n2 / 64) + n2 % 64 := by omega
      conv_rhs => rw [hn]
      rw [Finset.sum_range_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by simp) (Finset.sum_congr rfl fun j _ => rfl)
    rw [hcomb]
    refine Finset.sum_bij (fun j _ => lo2 + j) ?_ ?_ ?_ ?_
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hR, hnz⟩; rw [Finset.mem_range] at hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hnz⟩
    · intro j1 _ j2 _ heq; omega
    · intro i2 hi2; rcases Finset.mem_filter.mp hi2 with ⟨hI, hnz⟩; rw [Finset.mem_Ico] at hI
      exact ⟨i2 - lo2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.add_sub_of_le hI.1]⟩, Nat.add_sub_of_le hI.1⟩
    · intro _ _; rfl
  refine ⟨hok0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i2 hi2 hnz
    rw [Finset.mem_Ico] at hi2
    set j := i2 - lo2
    have hi2_eq : i2 = lo2 + j := by omega
    rw [hi2_eq] at hnz ⊢
    by_cases hlt : j < 64 * (n2 / 64)
    · simpa [Nat.zero_add] using hbd1 j hlt (by simpa [Nat.zero_add] using hnz)
    · rw [show lo2 + j = lo2 + (64 * (n2 / 64) + (j - 64 * (n2 / 64))) by omega] at hnz ⊢
      exact hbd2 (j - 64 * (n2 / 64)) (by omega) hnz
  · rw [hpA2, hpA1, Nat.add_assoc]; exact congrArg (pA + ·) (hbij fun i2 => mulHi a1 (getP p2A i2) * 2 ^ (128 * convIdx i1 i2))
  · rw [hpB2, hpB1, Nat.add_assoc]; exact congrArg (pB + ·) (hbij fun i2 => mulHi b1 (getP p2B i2) * 2 ^ (128 * convIdx i1 i2))
  · rw [htA2, htA1, Nat.add_assoc]; exact congrArg (tA + ·) (hbij fun i2 => mulHi a1 (getP p2A i2))
  · rw [htB2, htB1, Nat.add_assoc]; exact congrArg (tB + ·) (hbij fun i2 => mulHi b1 (getP p2B i2))

private theorem convOuter_spec (p1A p1B p2A p2B lo1 lo2 n2 n1 : ℕ)
    (hok : (convOuter p1A p1B p2A p2B lo1 lo2 n2 n1).2.2.2.2 = true) :
    let st := convOuter p1A p1B p2A p2B lo1 lo2 n2 n1
    let nz1 : ℕ → Prop := fun i1 => getP p1A i1 ≠ 0 ∨ getP p1B i1 ≠ 0
    let nz2 : ℕ → Prop := fun i2 => getP p2A i2 ≠ 0 ∨ getP p2B i2 ≠ 0
    (∀ i1 ∈ Finset.Ico lo1 (lo1 + n1), ∀ i2 ∈ Finset.Ico lo2 (lo2 + n2), (nz1 i1 ∧ nz2 i2) →
      -512 ≤ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) ∧ ((i1 : ℤ) - 512) + ((i2 : ℤ) - 512) < 512) ∧
    st.1 = ∑ i1 ∈ (Finset.Ico lo1 (lo1 + n1)).filter nz1,
      ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter nz2,
        mulHi (getP p1A i1) (getP p2A i2) * 2 ^ (128 * convIdx i1 i2) ∧
    st.2.1 = ∑ i1 ∈ (Finset.Ico lo1 (lo1 + n1)).filter nz1,
      ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter nz2,
        mulHi (getP p1B i1) (getP p2B i2) * 2 ^ (128 * convIdx i1 i2) ∧
    st.2.2.1 = ∑ i1 ∈ (Finset.Ico lo1 (lo1 + n1)).filter nz1,
      ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter nz2, mulHi (getP p1A i1) (getP p2A i2) ∧
    st.2.2.2.1 = ∑ i1 ∈ (Finset.Ico lo1 (lo1 + n1)).filter nz1,
      ∑ i2 ∈ (Finset.Ico lo2 (lo2 + n2)).filter nz2, mulHi (getP p1B i1) (getP p2B i2) := by
  intro st nz1 nz2
  let S2 := (Finset.Ico lo2 (lo2 + n2)).filter nz2
  have hstep : ∀ rem off1 pA pB tA tB ok,
      let st' := convOuterStep p1A p1B p2A p2B lo1 lo2 n2 rem off1 pA pB tA tB ok
      st'.2.2.2.2 = true →
      ok = true ∧
      (∀ j < rem, nz1 (lo1 + (off1 + j)) → ∀ i2 ∈ Finset.Ico lo2 (lo2 + n2), nz2 i2 →
        -512 ≤ (((lo1 + (off1 + j) : ℕ) : ℤ) - 512) + ((i2 : ℤ) - 512) ∧
        (((lo1 + (off1 + j) : ℕ) : ℤ) - 512) + ((i2 : ℤ) - 512) < 512) ∧
      st'.1 = pA + ∑ j ∈ (Finset.range rem).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + (off1 + j))) (getP p2A i2) * 2 ^ (128 * convIdx (lo1 + (off1 + j)) i2) ∧
      st'.2.1 = pB + ∑ j ∈ (Finset.range rem).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + (off1 + j))) (getP p2B i2) * 2 ^ (128 * convIdx (lo1 + (off1 + j)) i2) ∧
      st'.2.2.1 = tA + ∑ j ∈ (Finset.range rem).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + (off1 + j))) (getP p2A i2) ∧
      st'.2.2.2.1 = tB + ∑ j ∈ (Finset.range rem).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + (off1 + j))) (getP p2B i2) := by
    intro rem
    induction rem with
    | zero =>
      intro off1 pA pB tA tB ok st' hok'
      exact ⟨hok', fun j hj => by omega,
        by simp [st', convOuterStep], by simp [st', convOuterStep],
        by simp [st', convOuterStep], by simp [st', convOuterStep]⟩
    | succ m ih =>
      intro off1 pA pB tA tB ok st' hok'
      dsimp only [st', convOuterStep] at hok' ⊢
      rw [strictNat_eq, strictNat_eq] at hok' ⊢
      set i1 := lo1 + off1
      have hsh : ∀ f : ℕ → ℕ,
          ∑ j ∈ (Finset.range (m + 1)).filter (fun j => nz1 (lo1 + (off1 + j))), f (off1 + j) =
          (if nz1 (lo1 + off1) then f off1 else 0) +
          ∑ j ∈ (Finset.range m).filter (fun j => nz1 (lo1 + (off1 + 1 + j))), f (off1 + 1 + j) := by
        intro f
        rw [Finset.sum_filter, Finset.sum_range_succ', Finset.sum_filter]
        have hcon : ∑ j ∈ Finset.range m, (if nz1 (lo1 + (off1 + (j + 1))) then f (off1 + (j + 1)) else 0) =
            ∑ j ∈ Finset.range m, (if nz1 (lo1 + (off1 + 1 + j)) then f (off1 + 1 + j) else 0) :=
          Finset.sum_congr rfl fun j _ => by rw [show off1 + (j + 1) = off1 + 1 + j by omega]
        simp only [Nat.add_zero]; rw [hcon, Nat.add_comm]
      by_cases h0 : getP p1A i1 = 0 ∧ getP p1B i1 = 0
      · rw [ite_eq_left h0] at hok' ⊢
        rcases ih (off1 + 1) pA pB tA tB ok hok' with ⟨hok0, hbd, hpA, hpB, htA, htB⟩
        have hnot : ¬ nz1 (lo1 + off1) := by intro h; rcases h with h | h; exact h h0.1; exact h h0.2
        refine ⟨hok0, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj hnz i2 hi2 hnz2
          cases j with
          | zero => exact absurd hnz hnot
          | succ j' =>
            rw [show lo1 + (off1 + (j' + 1)) = lo1 + (off1 + 1 + j') by omega] at hnz ⊢
            exact hbd j' (by omega) hnz i2 hi2 hnz2
        · rw [hpA, hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + u)) (getP p2A i2) * 2 ^ (128 * convIdx (lo1 + u) i2)),
            ite_eq_right hnot, Nat.zero_add]
        · rw [hpB, hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + u)) (getP p2B i2) * 2 ^ (128 * convIdx (lo1 + u) i2)),
            ite_eq_right hnot, Nat.zero_add]
        · rw [htA, hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + u)) (getP p2A i2)), ite_eq_right hnot, Nat.zero_add]
        · rw [htB, hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + u)) (getP p2B i2)), ite_eq_right hnot, Nat.zero_add]
      · rw [ite_eq_right h0] at hok' ⊢
        have hnz0 : nz1 (lo1 + off1) := by by_contra hc; dsimp only [nz1] at hc; push Not at hc; exact h0 hc
        rw [let5s_eq] at hok' ⊢
        rcases hin : convInner p2A p2B i1 (getP p1A i1) (getP p1B i1) lo2 n2 pA pB tA tB ok with ⟨pA1, pB1, tA1, tB1, ok1⟩
        rw [hin] at hok'; dsimp only at hok' ⊢
        rcases ih (off1 + 1) pA1 pB1 tA1 tB1 ok1 hok' with ⟨hok1, hbd, hpA, hpB, htA, htB⟩
        have hinsp := convInner_spec p2A p2B i1 (getP p1A i1) (getP p1B i1) lo2 n2 pA pB tA tB ok (by rw [hin]; exact hok1)
        rw [hin] at hinsp; dsimp only at hinsp
        rcases hinsp with ⟨hok0, hbdI, hpAI, hpBI, htAI, htBI⟩
        refine ⟨hok0, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj hnz i2 hi2 hnz2
          cases j with
          | zero => simpa [i1] using hbdI i2 hi2 hnz2
          | succ j' =>
            rw [show lo1 + (off1 + (j' + 1)) = lo1 + (off1 + 1 + j') by omega] at hnz ⊢
            exact hbd j' (by omega) hnz i2 hi2 hnz2
        · rw [hpA, hpAI, Nat.add_assoc,
            hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + u)) (getP p2A i2) * 2 ^ (128 * convIdx (lo1 + u) i2)),
            ite_eq_left hnz0]
        · rw [hpB, hpBI, Nat.add_assoc,
            hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + u)) (getP p2B i2) * 2 ^ (128 * convIdx (lo1 + u) i2)),
            ite_eq_left hnz0]
        · rw [htA, htAI, Nat.add_assoc, hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + u)) (getP p2A i2)), ite_eq_left hnz0]
        · rw [htB, htBI, Nat.add_assoc, hsh (fun u => ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + u)) (getP p2B i2)), ite_eq_left hnz0]
  have hblk : ∀ blk off1 pA pB tA tB ok,
      let st' := convOuterBlocks p1A p1B p2A p2B lo1 lo2 n2 blk off1 pA pB tA tB ok
      st'.2.2.2.2 = true →
      ok = true ∧
      (∀ j < 64 * blk, nz1 (lo1 + (off1 + j)) → ∀ i2 ∈ Finset.Ico lo2 (lo2 + n2), nz2 i2 →
        -512 ≤ (((lo1 + (off1 + j) : ℕ) : ℤ) - 512) + ((i2 : ℤ) - 512) ∧
        (((lo1 + (off1 + j) : ℕ) : ℤ) - 512) + ((i2 : ℤ) - 512) < 512) ∧
      st'.1 = pA + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + (off1 + j))) (getP p2A i2) * 2 ^ (128 * convIdx (lo1 + (off1 + j)) i2) ∧
      st'.2.1 = pB + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + (off1 + j))) (getP p2B i2) * 2 ^ (128 * convIdx (lo1 + (off1 + j)) i2) ∧
      st'.2.2.1 = tA + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + (off1 + j))) (getP p2A i2) ∧
      st'.2.2.2.1 = tB + ∑ j ∈ (Finset.range (64 * blk)).filter (fun j => nz1 (lo1 + (off1 + j))),
        ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + (off1 + j))) (getP p2B i2) := by
    intro blk
    induction blk with
    | zero =>
      intro off1 pA pB tA tB ok st' hok'
      exact ⟨hok', fun j hj => by omega,
        by simp [st', convOuterBlocks], by simp [st', convOuterBlocks],
        by simp [st', convOuterBlocks], by simp [st', convOuterBlocks]⟩
    | succ m ih =>
      intro off1 pA pB tA tB ok st' hok'
      dsimp only [st', convOuterBlocks] at hok' ⊢
      rw [let5s_eq] at hok' ⊢
      rcases h1 : convOuterStep p1A p1B p2A p2B lo1 lo2 n2 64 off1 pA pB tA tB ok with ⟨pA1, pB1, tA1, tB1, ok1⟩
      rw [h1] at hok'; dsimp only at hok' ⊢
      rcases ih (off1 + 64) pA1 pB1 tA1 tB1 ok1 hok' with ⟨hok1, hbd2, hpA2, hpB2, htA2, htB2⟩
      have hs1 := hstep 64 off1 pA pB tA tB ok
      rw [h1] at hs1; dsimp only at hs1
      rcases hs1 hok1 with ⟨hok0, hbd1, hpA1, hpB1, htA1, htB1⟩
      have hsp : ∀ f : ℕ → ℕ,
          (∑ j ∈ (Finset.range 64).filter (fun j => nz1 (lo1 + (off1 + j))), f (off1 + j)) +
          ∑ j ∈ (Finset.range (64 * m)).filter (fun j => nz1 (lo1 + (off1 + 64 + j))), f (off1 + 64 + j) =
          ∑ j ∈ (Finset.range (64 * (m + 1))).filter (fun j => nz1 (lo1 + (off1 + j))), f (off1 + j) := by
        intro f
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
            show 64 * (m + 1) = 64 + 64 * m by omega, Finset.sum_range_add]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by rw [show off1 + (64 + j) = off1 + 64 + j by omega])
      refine ⟨hok0, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj hnz i2 hi2 hnz2
        by_cases h64 : j < 64
        · exact hbd1 j h64 hnz i2 hi2 hnz2
        · rw [show lo1 + (off1 + j) = lo1 + (off1 + 64 + (j - 64)) by omega] at hnz ⊢
          exact hbd2 (j - 64) (by omega) hnz i2 hi2 hnz2
      · rw [hpA2, hpA1, Nat.add_assoc]
        exact congrArg (pA + ·) (hsp fun u => ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + u)) (getP p2A i2) * 2 ^ (128 * convIdx (lo1 + u) i2))
      · rw [hpB2, hpB1, Nat.add_assoc]
        exact congrArg (pB + ·) (hsp fun u => ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + u)) (getP p2B i2) * 2 ^ (128 * convIdx (lo1 + u) i2))
      · rw [htA2, htA1, Nat.add_assoc]
        exact congrArg (tA + ·) (hsp fun u => ∑ i2 ∈ S2, mulHi (getP p1A (lo1 + u)) (getP p2A i2))
      · rw [htB2, htB1, Nat.add_assoc]
        exact congrArg (tB + ·) (hsp fun u => ∑ i2 ∈ S2, mulHi (getP p1B (lo1 + u)) (getP p2B i2))
  dsimp only [st, convOuter] at hok ⊢
  rw [let5s_eq] at hok ⊢
  rcases h1 : convOuterBlocks p1A p1B p2A p2B lo1 lo2 n2 (n1 / 64) 0 0 0 0 0 true with ⟨pA1, pB1, tA1, tB1, ok1⟩
  rw [h1] at hok; dsimp only at hok ⊢
  rcases hstep (n1 % 64) (64 * (n1 / 64)) pA1 pB1 tA1 tB1 ok1 hok with ⟨hok1, hbd2, hpA2, hpB2, htA2, htB2⟩
  have hb1 := hblk (n1 / 64) 0 0 0 0 0 true
  rw [h1] at hb1; dsimp only at hb1
  rcases hb1 hok1 with ⟨_, hbd1, hpA1, hpB1, htA1, htB1⟩
  have hbij : ∀ f : ℕ → ℕ,
      (∑ j ∈ (Finset.range (64 * (n1 / 64))).filter (fun j => nz1 (lo1 + (0 + j))), f (lo1 + (0 + j))) +
      ∑ j ∈ (Finset.range (n1 % 64)).filter (fun j => nz1 (lo1 + (64 * (n1 / 64) + j))), f (lo1 + (64 * (n1 / 64) + j)) =
      ∑ i1 ∈ (Finset.Ico lo1 (lo1 + n1)).filter nz1, f i1 := by
    intro f
    have hcomb : (∑ j ∈ (Finset.range (64 * (n1 / 64))).filter (fun j => nz1 (lo1 + (0 + j))), f (lo1 + (0 + j))) +
        ∑ j ∈ (Finset.range (n1 % 64)).filter (fun j => nz1 (lo1 + (64 * (n1 / 64) + j))), f (lo1 + (64 * (n1 / 64) + j)) =
        ∑ j ∈ (Finset.range n1).filter (fun j => nz1 (lo1 + j)), f (lo1 + j) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      have hn : n1 = 64 * (n1 / 64) + n1 % 64 := by omega
      conv_rhs => rw [hn]
      rw [Finset.sum_range_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by simp) (Finset.sum_congr rfl fun j _ => rfl)
    rw [hcomb]
    refine Finset.sum_bij (fun j _ => lo1 + j) ?_ ?_ ?_ ?_
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hR, hnz⟩; rw [Finset.mem_range] at hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hnz⟩
    · intro j1 _ j2 _ heq; omega
    · intro i1 hi1; rcases Finset.mem_filter.mp hi1 with ⟨hI, hnz⟩; rw [Finset.mem_Ico] at hI
      exact ⟨i1 - lo1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.add_sub_of_le hI.1]⟩, Nat.add_sub_of_le hI.1⟩
    · intro _ _; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i1 hi1 i2 hi2 ⟨hnz1, hnz2⟩
    rw [Finset.mem_Ico] at hi1
    set j := i1 - lo1
    have hi1_eq : i1 = lo1 + j := by omega
    rw [hi1_eq] at hnz1 ⊢
    by_cases hlt : j < 64 * (n1 / 64)
    · simpa [Nat.zero_add] using hbd1 j hlt (by simpa [Nat.zero_add] using hnz1) i2 hi2 hnz2
    · rw [show lo1 + j = lo1 + (64 * (n1 / 64) + (j - 64 * (n1 / 64))) by omega] at hnz1 ⊢
      exact hbd2 (j - 64 * (n1 / 64)) (by omega) hnz1 i2 hi2 hnz2
  · rw [hpA2, hpA1, Nat.zero_add]
    exact hbij fun i1 => ∑ i2 ∈ S2, mulHi (getP p1A i1) (getP p2A i2) * 2 ^ (128 * convIdx i1 i2)
  · rw [hpB2, hpB1, Nat.zero_add]
    exact hbij fun i1 => ∑ i2 ∈ S2, mulHi (getP p1B i1) (getP p2B i2) * 2 ^ (128 * convIdx i1 i2)
  · rw [htA2, htA1, Nat.zero_add]; exact hbij fun i1 => ∑ i2 ∈ S2, mulHi (getP p1A i1) (getP p2A i2)
  · rw [htB2, htB1, Nat.zero_add]; exact hbij fun i1 => ∑ i2 ∈ S2, mulHi (getP p1B i1) (getP p2B i2)

theorem convPair_sound (p1 p2 : ℕ × ℕ) (lo1 hi1 lo2 hi2 : ℕ)
    (hok : (convPair p1 p2 lo1 hi1 lo2 hi2).2.2 = true) :
    let res := convPair p1 p2 lo1 hi1 lo2 hi2
    (∀ k1 ∈ IccBk, ∀ k2 ∈ IccBk,
      ((getP p1.1 (k1 + 512).toNat ≠ 0 ∨ getP p1.2 (k1 + 512).toNat ≠ 0) ∧
       (getP p2.1 (k2 + 512).toNat ≠ 0 ∨ getP p2.2 (k2 + 512).toNat ≠ 0)) →
      k1 + k2 ∈ IccBk) ∧
    (∀ k ∈ IccBk,
      ∑ p ∈ (IccBk ×ˢ IccBk).filter (fun p => p.1 + p.2 = k),
        ((getP p1.1 (p.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (p.2 + 512).toNat : ℝ) / (SC : ℝ)) ≤
      (getP res.1 (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
    (∀ k ∈ IccBk,
      ∑ p ∈ (IccBk ×ˢ IccBk).filter (fun p => p.1 + p.2 = k),
        ((getP p1.2 (p.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (p.2 + 512).toNat : ℝ) / (SC : ℝ)) ≤
      (getP res.2.1 (k + 512).toNat : ℝ) / (SC : ℝ)) := by
  intro res
  rcases hres : convOuter p1.1 p1.2 p2.1 p2.2 lo1 lo2 (hi2 - lo2) (hi1 - lo1) with ⟨rA, rB, tA, tB, rOk⟩
  dsimp only [res, convPair] at hok ⊢
  rw [let5s_eq, hres] at hok ⊢; dsimp only at hok ⊢
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, hbounds⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hz2⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hout_ok, hz1⟩
  rw [decide_eq_true_eq] at hbounds
  rcases hbounds with ⟨hle1, hhi1, hle2, hhi2, htA_lt, htB_lt⟩
  have hzero1 := allZeroOutside_sound hz1
  have hzero2 := allZeroOutside_sound hz2
  have hsp := convOuter_spec p1.1 p1.2 p2.1 p2.2 lo1 lo2 (hi2 - lo2) (hi1 - lo1) (by rw [hres]; exact hout_ok)
  rw [hres, Nat.add_sub_of_le hle1, Nat.add_sub_of_le hle2] at hsp; dsimp only at hsp
  rcases hsp with ⟨hbd, hpA_eq, hpB_eq, htA_eq, htB_eq⟩
  let nz1 : ℕ → Prop := fun i1 => getP p1.1 i1 ≠ 0 ∨ getP p1.2 i1 ≠ 0
  let nz2 : ℕ → Prop := fun i2 => getP p2.1 i2 ≠ 0 ∨ getP p2.2 i2 ≠ 0
  let Pnz := (Finset.Ico lo1 hi1).filter nz1 ×ˢ (Finset.Ico lo2 hi2).filter nz2
  have hmaps : ∀ u ∈ Pnz, convIdx u.1 u.2 < 1024 := fun u hu => by
    rcases Finset.mem_product.mp hu with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨hi1', hnz1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hi2', hnz2⟩
    have := hbd u.1 hi1' u.2 hi2' ⟨hnz1, hnz2⟩
    dsimp only [convIdx]; omega
  rw [← Finset.sum_product'] at hpA_eq hpB_eq htA_eq htB_eq
  have hfibA := pack_sum_fiberwise Pnz (fun u => convIdx u.1 u.2) (fun u => mulHi (getP p1.1 u.1) (getP p2.1 u.2)) hmaps
  have hfibB := pack_sum_fiberwise Pnz (fun u => convIdx u.1 u.2) (fun u => mulHi (getP p1.2 u.1) (getP p2.2 u.2)) hmaps
  have hgetA := getP_of_pack_sum (hpA_eq.trans hfibA.1) (htA_eq.trans hfibA.2) htA_lt
  have hgetB := getP_of_pack_sum (hpB_eq.trans hfibB.1) (htB_eq.trans hfibB.2) htB_lt
  have hbd_all : ∀ k1 ∈ IccBk, ∀ k2 ∈ IccBk,
      (nz1 (k1 + 512).toNat ∧ nz2 (k2 + 512).toNat) → k1 + k2 ∈ IccBk := by
    intro k1 hk1 k2 hk2 hnz
    rcases mem_IccBk_iff.mp hk1 with ⟨h1a, h1b⟩
    rcases mem_IccBk_iff.mp hk2 with ⟨h2a, h2b⟩
    have hi1_in : lo1 ≤ (k1 + 512).toNat ∧ (k1 + 512).toNat < hi1 := by
      by_contra hnot
      have hz := hzero1 (k1 + 512).toNat (by omega) hnot
      rcases hnz.1 with ha | ha; exact ha hz.1; exact ha hz.2
    have hi2_in : lo2 ≤ (k2 + 512).toNat ∧ (k2 + 512).toNat < hi2 := by
      by_contra hnot
      have hz := hzero2 (k2 + 512).toNat (by omega) hnot
      rcases hnz.2 with hb | hb; exact hb hz.1; exact hb hz.2
    have h := hbd (k1 + 512).toNat (Finset.mem_Ico.mpr hi1_in) (k2 + 512).toNat (Finset.mem_Ico.mpr hi2_in) hnz
    rw [mem_IccBk_iff]; omega
  have hsum_channel : ∀ (f1 f2 : ℕ → ℕ) (hf1 : ∀ i, f1 i ≠ 0 → nz1 i) (hf2 : ∀ i, f2 i ≠ 0 → nz2 i) (k : ℤ),
      k ∈ IccBk →
      ∑ q ∈ (IccBk ×ˢ IccBk).filter (fun q => q.1 + q.2 = k),
        ((f1 (q.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((f2 (q.2 + 512).toNat : ℝ) / (SC : ℝ)) ≤
      ((∑ u ∈ Pnz.filter (fun u => convIdx u.1 u.2 = (k + 512).toNat), mulHi (f1 u.1) (f2 u.2) : ℕ) : ℝ) / (SC : ℝ) := by
    intro f1 f2 hf1 hf2 k hk
    rcases mem_IccBk_iff.mp hk with ⟨hk1, hk2⟩
    let Sleft := ((IccBk ×ˢ IccBk).filter (fun q => q.1 + q.2 = k)).filter
      (fun q => nz1 (q.1 + 512).toNat ∧ nz2 (q.2 + 512).toNat)
    have hdrop : ∑ q ∈ (IccBk ×ˢ IccBk).filter (fun q => q.1 + q.2 = k),
          ((f1 (q.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((f2 (q.2 + 512).toNat : ℝ) / (SC : ℝ)) =
        ∑ q ∈ Sleft, ((f1 (q.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((f2 (q.2 + 512).toNat : ℝ) / (SC : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
      have : ¬ (nz1 (q.1 + 512).toNat ∧ nz2 (q.2 + 512).toNat) := fun h => hnot (Finset.mem_filter.mpr ⟨by assumption, h⟩)
      by_cases h1 : f1 (q.1 + 512).toNat = 0
      · simp [h1]
      · by_cases h2 : f2 (q.2 + 512).toNat = 0
        · simp [h2]
        · exact absurd ⟨hf1 _ h1, hf2 _ h2⟩ this
    rw [hdrop, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    have hbij : ∑ q ∈ Sleft, ((f1 (q.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((f2 (q.2 + 512).toNat : ℝ) / (SC : ℝ)) =
        ∑ u ∈ Pnz.filter (fun u => convIdx u.1 u.2 = (k + 512).toNat),
          ((f1 u.1 : ℝ) / (SC : ℝ)) * ((f2 u.2 : ℝ) / (SC : ℝ)) := by
      refine Finset.sum_bij (fun q _ => ((q.1 + 512).toNat, (q.2 + 512).toNat)) ?_ ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq1, hnz1, hnz2⟩
        rcases Finset.mem_filter.mp hq1 with ⟨hp, hsum⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rcases mem_IccBk_iff.mp h1 with ⟨_, _⟩; rcases mem_IccBk_iff.mp h2 with ⟨_, _⟩
        have hi1_in : lo1 ≤ (q.1 + 512).toNat ∧ (q.1 + 512).toNat < hi1 := by
          by_contra hc; have hz := hzero1 (q.1 + 512).toNat (by omega) hc
          rcases hnz1 with h | h; exact h hz.1; exact h hz.2
        have hi2_in : lo2 ≤ (q.2 + 512).toNat ∧ (q.2 + 512).toNat < hi2 := by
          by_contra hc; have hz := hzero2 (q.2 + 512).toNat (by omega) hc
          rcases hnz2 with h | h; exact h hz.1; exact h hz.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi1_in, hnz1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi2_in, hnz2⟩⟩, ?_⟩
        dsimp only [convIdx]; omega
      · intro q1 hq1 q2 hq2 heq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1 with ⟨h1a, h1b⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1 with ⟨h2a, h2b⟩
        rcases mem_IccBk_iff.mp h1a with ⟨_, _⟩; rcases mem_IccBk_iff.mp h1b with ⟨_, _⟩
        rcases mem_IccBk_iff.mp h2a with ⟨_, _⟩; rcases mem_IccBk_iff.mp h2b with ⟨_, _⟩
        have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
        exact Prod.ext (by omega) (by omega)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huP, hidx⟩
        rcases Finset.mem_product.mp huP with ⟨hu1, hu2⟩
        rcases Finset.mem_filter.mp hu1 with ⟨hI1, hnz1⟩
        rcases Finset.mem_filter.mp hu2 with ⟨hI2, hnz2⟩
        have hbdu := hbd u.1 hI1 u.2 hI2 ⟨hnz1, hnz2⟩
        rw [Finset.mem_Ico] at hI1 hI2
        dsimp only [convIdx] at hidx
        refine ⟨((u.1 : ℤ) - 512, (u.2 : ℤ) - 512), ?_, Prod.ext (by omega) (by omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_IccBk_iff.mpr (by omega), mem_IccBk_iff.mpr (by omega)⟩, by omega⟩, ?_⟩
        exact ⟨by simpa [show ((u.1 : ℤ) - 512 + 512).toNat = u.1 by omega] using hnz1,
               by simpa [show ((u.2 : ℤ) - 512 + 512).toNat = u.2 by omega] using hnz2⟩
      · intro _ _; rfl
    rw [hbij]
    exact Finset.sum_le_sum fun u _ => le_mulHi (f1 u.1) (f2 u.2)
  refine ⟨hbd_all, fun k hk => ?_, fun k hk => ?_⟩
  · rcases mem_IccBk_iff.mp hk with ⟨hk1, hk2⟩
    rw [hgetA (k + 512).toNat (by omega)]
    exact hsum_channel (getP p1.1) (getP p2.1) (fun _ h => Or.inl h) (fun _ h => Or.inl h) k hk
  · rcases mem_IccBk_iff.mp hk with ⟨hk1, hk2⟩
    rw [hgetB (k + 512).toNat (by omega)]
    exact hsum_channel (getP p1.2) (getP p2.2) (fun _ h => Or.inr h) (fun _ h => Or.inr h) k hk


@[expose] def sufInit (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, idx, acc => sufInit t rem (idx + 1) (acc + getP t idx)

@[expose] def dotAStep (p1A p2A m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, sA, acc => (acc, sA)
  | rem + 1, off, sA, acc =>
    strictNat (getP p1A off) fun a1 =>
    strictNat (if a1 = 0 then acc else acc + mulHi a1 sA) fun acc' =>
    strictNat (if off + 1 + m ≤ 1024 then sA + getP p2A (1024 - m - (off + 1)) else sA) fun sA' =>
    dotAStep p1A p2A m rem (off + 1) sA' acc'

@[expose] def dotABlocks (p1A p2A m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, sA, acc => (acc, sA)
  | blk + 1, off, sA, acc =>
    let2s (dotAStep p1A p2A m 64 off sA acc) fun acc' sA' =>
      dotABlocks p1A p2A m blk (off + 64) sA' acc'

@[expose] def dotBStep (p1B p2B m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, sB, acc => (acc, sB)
  | rem + 1, step, sB, acc =>
    strictNat (getP p1B (1023 - step)) fun b1 =>
    strictNat (if b1 = 0 then acc else acc + mulHi b1 sB) fun acc' =>
    strictNat (if m ≤ step + 1 ∧ step + 1 - m < 1024 then sB + getP p2B (step + 1 - m) else sB) fun sB' =>
    dotBStep p1B p2B m rem (step + 1) sB' acc'

@[expose] def dotBBlocks (p1B p2B m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, sB, acc => (acc, sB)
  | blk + 1, step, sB, acc =>
    let2s (dotBStep p1B p2B m 64 step sB acc) fun acc' sB' =>
      dotBBlocks p1B p2B m blk (step + 64) sB' acc'

@[expose] def dotGePair (p1 p2 : ℕ × ℕ) (m : ℕ) : ℕ :=
  strictNat (sufInit p2.1 (min m 1024) (1024 - m) 0) fun sA0 =>
  strictNat (if m = 0 then getP p2.2 0 else 0) fun sB0 =>
  (dotABlocks p1.1 p2.1 m 16 0 sA0 0).1 + (dotBBlocks p1.2 p2.2 m 16 0 sB0 0).1

private theorem sufInit_eq (t : ℕ) :
    ∀ rem idx acc, sufInit t rem idx acc = acc + ∑ j ∈ Finset.Ico idx (idx + rem), getP t j := by
  intro rem
  induction rem with
  | zero => intro idx acc; simp [sufInit]
  | succ k ih =>
    intro idx acc
    dsimp only [sufInit]; rw [ih (idx + 1)]
    have hIco : Finset.Ico idx (idx + (k + 1)) = insert idx (Finset.Ico (idx + 1) (idx + 1 + k)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), Nat.add_assoc]

theorem dotGePair_sound (p1 p2 : ℕ × ℕ) (m : ℕ) :
    ∑ k1 ∈ IccBk, ∑ k2 ∈ IccBk,
      (if -(m : ℤ) ≤ k1 + k2 then
        ((getP p1.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (k2 + 512).toNat : ℝ) / (SC : ℝ))
       else
        ((getP p1.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (k2 + 512).toNat : ℝ) / (SC : ℝ))) ≤
      (dotGePair p1 p2 m : ℝ) / (SC : ℝ) := by
  let sAOf : ℕ → ℕ := fun off => ∑ j2 ∈ Finset.Ico (1024 - m - off) 1024, getP p2.1 j2
  let sBOf : ℕ → ℕ := fun step => ∑ j2 ∈ Finset.range (min (step + 1 - m) 1024), getP p2.2 j2
  have hsA_step : ∀ off,
      (if off + 1 + m ≤ 1024 then sAOf off + getP p2.1 (1024 - m - (off + 1)) else sAOf off) = sAOf (off + 1) := by
    intro off
    dsimp only [sAOf]
    by_cases h : off + 1 + m ≤ 1024
    · rw [ite_eq_left h]
      have hIco : Finset.Ico (1024 - m - (off + 1)) 1024 =
          insert (1024 - m - (off + 1)) (Finset.Ico (1024 - m - off) 1024) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp; omega), Nat.add_comm]
    · rw [ite_eq_right h]
      congr 1; ext j; simp only [Finset.mem_Ico]; omega
  have hsB_step : ∀ step,
      (if m ≤ step + 1 ∧ step + 1 - m < 1024 then sBOf step + getP p2.2 (step + 1 - m) else sBOf step) = sBOf (step + 1) := by
    intro step
    dsimp only [sBOf]
    by_cases h : m ≤ step + 1 ∧ step + 1 - m < 1024
    · rw [ite_eq_left h]
      have hmin : min (step + 1 + 1 - m) 1024 = (step + 1 - m) + 1 := by omega
      have hmin0 : min (step + 1 - m) 1024 = step + 1 - m := by omega
      rw [hmin, hmin0, Finset.sum_range_succ]
    · rw [ite_eq_right h]
      have hmin : min (step + 1 + 1 - m) 1024 = min (step + 1 - m) 1024 := by omega
      rw [hmin]
  have hdotAStep : ∀ rem off acc,
      dotAStep p1.1 p2.1 m rem off (sAOf off) acc =
      (acc + ∑ j ∈ Finset.range rem,
        (if getP p1.1 (off + j) = 0 then 0 else mulHi (getP p1.1 (off + j)) (sAOf (off + j))),
       sAOf (off + rem)) := by
    intro rem
    induction rem with
    | zero => intro off acc; simp [dotAStep]
    | succ k ih =>
      intro off acc
      dsimp only [dotAStep]; rw [strictNat_eq, strictNat_eq, strictNat_eq, hsA_step off, ih (off + 1)]
      refine Prod.ext ?_ (by dsimp only; exact congrArg sAOf (by omega))
      dsimp only
      have hsh : ∀ f : ℕ → ℕ, f off + ∑ j ∈ Finset.range k, f (off + 1 + j) = ∑ j ∈ Finset.range (k + 1), f (off + j) := by
        intro f; rw [Finset.sum_range_succ']
        have hcon : ∑ j ∈ Finset.range k, f (off + 1 + j) = ∑ j ∈ Finset.range k, f (off + (j + 1)) :=
          Finset.sum_congr rfl fun j _ => congrArg f (by omega)
        rw [hcon, Nat.add_zero, Nat.add_comm]
      by_cases h0 : getP p1.1 off = 0
      · rw [ite_eq_left h0, ← hsh (fun u => if getP p1.1 u = 0 then 0 else mulHi (getP p1.1 u) (sAOf u)),
          ite_eq_left h0, Nat.zero_add]
      · rw [ite_eq_right h0, Nat.add_assoc,
          ← hsh (fun u => if getP p1.1 u = 0 then 0 else mulHi (getP p1.1 u) (sAOf u)), ite_eq_right h0]
  have hdotABlk : ∀ blk off acc,
      dotABlocks p1.1 p2.1 m blk off (sAOf off) acc =
      (acc + ∑ j ∈ Finset.range (64 * blk),
        (if getP p1.1 (off + j) = 0 then 0 else mulHi (getP p1.1 (off + j)) (sAOf (off + j))),
       sAOf (off + 64 * blk)) := by
    intro blk
    induction blk with
    | zero => intro off acc; simp [dotABlocks]
    | succ k ih =>
      intro off acc
      dsimp only [dotABlocks]; rw [let2s_eq, hdotAStep 64 off acc]; dsimp only; rw [ih (off + 64)]
      refine Prod.ext ?_ (by dsimp only; exact congrArg sAOf (by omega))
      dsimp only; rw [Nat.add_assoc, show 64 * (k + 1) = 64 + 64 * k by omega, Finset.sum_range_add]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [show off + 64 + j = off + (64 + j) by omega]
  have hdotBStep : ∀ rem step acc,
      dotBStep p1.2 p2.2 m rem step (sBOf step) acc =
      (acc + ∑ j ∈ Finset.range rem,
        (if getP p1.2 (1023 - (step + j)) = 0 then 0 else mulHi (getP p1.2 (1023 - (step + j))) (sBOf (step + j))),
       sBOf (step + rem)) := by
    intro rem
    induction rem with
    | zero => intro step acc; simp [dotBStep]
    | succ k ih =>
      intro step acc
      dsimp only [dotBStep]; rw [strictNat_eq, strictNat_eq, strictNat_eq, hsB_step step, ih (step + 1)]
      refine Prod.ext ?_ (by dsimp only; exact congrArg sBOf (by omega))
      dsimp only
      have hsh : ∀ f : ℕ → ℕ, f step + ∑ j ∈ Finset.range k, f (step + 1 + j) = ∑ j ∈ Finset.range (k + 1), f (step + j) := by
        intro f; rw [Finset.sum_range_succ']
        have hcon : ∑ j ∈ Finset.range k, f (step + 1 + j) = ∑ j ∈ Finset.range k, f (step + (j + 1)) :=
          Finset.sum_congr rfl fun j _ => congrArg f (by omega)
        rw [hcon, Nat.add_zero, Nat.add_comm]
      by_cases h0 : getP p1.2 (1023 - step) = 0
      · rw [ite_eq_left h0, ← hsh (fun u => if getP p1.2 (1023 - u) = 0 then 0 else mulHi (getP p1.2 (1023 - u)) (sBOf u)),
          ite_eq_left h0, Nat.zero_add]
      · rw [ite_eq_right h0, Nat.add_assoc,
          ← hsh (fun u => if getP p1.2 (1023 - u) = 0 then 0 else mulHi (getP p1.2 (1023 - u)) (sBOf u)), ite_eq_right h0]
  have hdotBBlk : ∀ blk step acc,
      dotBBlocks p1.2 p2.2 m blk step (sBOf step) acc =
      (acc + ∑ j ∈ Finset.range (64 * blk),
        (if getP p1.2 (1023 - (step + j)) = 0 then 0 else mulHi (getP p1.2 (1023 - (step + j))) (sBOf (step + j))),
       sBOf (step + 64 * blk)) := by
    intro blk
    induction blk with
    | zero => intro step acc; simp [dotBBlocks]
    | succ k ih =>
      intro step acc
      dsimp only [dotBBlocks]; rw [let2s_eq, hdotBStep 64 step acc]; dsimp only; rw [ih (step + 64)]
      refine Prod.ext ?_ (by dsimp only; exact congrArg sBOf (by omega))
      dsimp only; rw [Nat.add_assoc, show 64 * (k + 1) = 64 + 64 * k by omega, Finset.sum_range_add]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [show step + 64 + j = step + (64 + j) by omega]
  have hsA0 : sufInit p2.1 (min m 1024) (1024 - m) 0 = sAOf 0 := by
    rw [sufInit_eq, Nat.zero_add]; dsimp only [sAOf]
    congr 1; ext j; simp only [Finset.mem_Ico]; omega
  have hsB0 : (if m = 0 then getP p2.2 0 else 0) = sBOf 0 := by
    dsimp only [sBOf]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [ite_eq_right hm0]
      have : min (0 + 1 - m) 1024 = 0 := by omega
      rw [this]; simp
  have hdot_eq : dotGePair p1 p2 m =
      (∑ j1 ∈ Finset.range 1024, if getP p1.1 j1 = 0 then 0 else mulHi (getP p1.1 j1) (sAOf j1)) +
      (∑ step ∈ Finset.range 1024, if getP p1.2 (1023 - step) = 0 then 0 else mulHi (getP p1.2 (1023 - step)) (sBOf step)) := by
    dsimp only [dotGePair]
    rw [strictNat_eq, strictNat_eq, hsA0, hsB0, hdotABlk 16 0 0, hdotBBlk 16 0 0]; dsimp only
    simp only [Nat.zero_add]
  have hsplit_main : ∑ k1 ∈ IccBk, ∑ k2 ∈ IccBk,
        (if -(m : ℤ) ≤ k1 + k2 then
          ((getP p1.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (k2 + 512).toNat : ℝ) / (SC : ℝ))
         else
          ((getP p1.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (k2 + 512).toNat : ℝ) / (SC : ℝ))) =
      (∑ j1 ∈ Finset.range 1024, ((getP p1.1 j1 : ℝ) / (SC : ℝ)) * ((sAOf j1 : ℝ) / (SC : ℝ))) +
      (∑ step ∈ Finset.range 1024, ((getP p1.2 (1023 - step) : ℝ) / (SC : ℝ)) * ((sBOf step : ℝ) / (SC : ℝ))) := by
    have h1 : ∀ k1 ∈ IccBk,
        ∑ k2 ∈ IccBk,
          (if -(m : ℤ) ≤ k1 + k2 then
            ((getP p1.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (k2 + 512).toNat : ℝ) / (SC : ℝ))
           else
            ((getP p1.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (k2 + 512).toNat : ℝ) / (SC : ℝ))) =
        ((getP p1.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((sAOf (k1 + 512).toNat : ℝ) / (SC : ℝ)) +
        ((getP p1.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((sBOf (1023 - (k1 + 512).toNat) : ℝ) / (SC : ℝ)) := by
      intro k1 hk1
      rcases mem_IccBk_iff.mp hk1 with ⟨hk1a, hk1b⟩
      rw [Finset.sum_ite, ← Finset.mul_sum, ← Finset.mul_sum]
      have hA_eq : ∑ k2 ∈ IccBk.filter (fun k2 => -(m : ℤ) ≤ k1 + k2),
            (getP p2.1 (k2 + 512).toNat : ℝ) / (SC : ℝ) = (sAOf (k1 + 512).toNat : ℝ) / (SC : ℝ) := by
        dsimp only [sAOf]
        rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
        refine Finset.sum_bij (fun k2 _ => (k2 + 512).toNat) ?_ ?_ ?_ ?_
        · intro k2 hk2; rcases Finset.mem_filter.mp hk2 with ⟨hI, hT⟩; rcases mem_IccBk_iff.mp hI with ⟨_, _⟩
          rw [Finset.mem_Ico]; omega
        · intro a ha b hb heq
          rcases mem_IccBk_iff.mp (Finset.mem_filter.mp ha).1 with ⟨_, _⟩
          rcases mem_IccBk_iff.mp (Finset.mem_filter.mp hb).1 with ⟨_, _⟩; omega
        · intro j2 hj2; rw [Finset.mem_Ico] at hj2
          exact ⟨(j2 : ℤ) - 512, Finset.mem_filter.mpr ⟨mem_IccBk_iff.mpr (by omega), by omega⟩, by omega⟩
        · intro _ _; rfl
      have hB_eq : ∑ k2 ∈ IccBk.filter (fun k2 => ¬ -(m : ℤ) ≤ k1 + k2),
            (getP p2.2 (k2 + 512).toNat : ℝ) / (SC : ℝ) = (sBOf (1023 - (k1 + 512).toNat) : ℝ) / (SC : ℝ) := by
        dsimp only [sBOf]
        rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
        refine Finset.sum_bij (fun k2 _ => (k2 + 512).toNat) ?_ ?_ ?_ ?_
        · intro k2 hk2; rcases Finset.mem_filter.mp hk2 with ⟨hI, hT⟩; rcases mem_IccBk_iff.mp hI with ⟨_, _⟩
          rw [Finset.mem_range]; omega
        · intro a ha b hb heq
          rcases mem_IccBk_iff.mp (Finset.mem_filter.mp ha).1 with ⟨_, _⟩
          rcases mem_IccBk_iff.mp (Finset.mem_filter.mp hb).1 with ⟨_, _⟩; omega
        · intro j2 hj2; rw [Finset.mem_range] at hj2
          exact ⟨(j2 : ℤ) - 512, Finset.mem_filter.mpr ⟨mem_IccBk_iff.mpr (by omega), by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hA_eq, hB_eq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_bij (fun k1 _ => (k1 + 512).toNat)
        (fun k1 hk1 => by rcases mem_IccBk_iff.mp hk1 with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega))
        (fun a ha b hb heq => by rcases mem_IccBk_iff.mp ha with ⟨_, _⟩; rcases mem_IccBk_iff.mp hb with ⟨_, _⟩; omega)
        (fun j1 hj1 => by rw [Finset.mem_range] at hj1; exact ⟨(j1 : ℤ) - 512, mem_IccBk_iff.mpr (by omega), by omega⟩)
        (fun _ _ => rfl)
    · refine Finset.sum_bij (fun k1 _ => 1023 - (k1 + 512).toNat)
        (fun k1 hk1 => by rcases mem_IccBk_iff.mp hk1 with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega))
        (fun a ha b hb heq => by rcases mem_IccBk_iff.mp ha with ⟨_, _⟩; rcases mem_IccBk_iff.mp hb with ⟨_, _⟩; omega)
        (fun step hstep => by rw [Finset.mem_range] at hstep; exact ⟨(1023 - step : ℕ) - 512, mem_IccBk_iff.mpr (by omega), by omega⟩)
        (fun k1 hk1 => by rcases mem_IccBk_iff.mp hk1 with ⟨_, _⟩; rw [show 1023 - (1023 - (k1 + 512).toNat) = (k1 + 512).toNat by omega])
  rw [hsplit_main, hdot_eq, Nat.cast_add, add_div, Nat.cast_sum, Nat.cast_sum,
      div_eq_mul_inv, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine add_le_add (Finset.sum_le_sum fun j1 _ => ?_) (Finset.sum_le_sum fun step _ => ?_)
  · by_cases h0 : getP p1.1 j1 = 0
    · simp [h0]
    · rw [ite_eq_right h0]; exact le_mulHi _ _
  · by_cases h0 : getP p1.2 (1023 - step) = 0
    · simp [h0]
    · rw [ite_eq_right h0]; exact le_mulHi _ _


def ValidShiftBucket (βD : ℝ) (s : ℤ) (bk : ℤ → ℤ) (p : ℕ × ℕ) : Prop :=
  let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
  (∀ d ∈ Ds, bk d ∈ IccBk) ∧
  (∀ k ∈ IccBk,
    ∑ d ∈ Ds.filter (fun d => bk d = k), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
      (getP p.1 (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
  (∀ k ∈ IccBk,
    ∑ d ∈ Ds.filter (fun d => bk d = k), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
      (getP p.2 (k + 512).toNat : ℝ) / (SC : ℝ))

theorem validShiftBucket_mk {βD : ℝ} {s : ℤ} {bk : ℤ → ℤ} {pA pB : ℕ}
    (h : let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
      (∀ d ∈ Ds, bk d ∈ IccBk) ∧
      (∀ k ∈ IccBk,
        ∑ d ∈ Ds.filter (fun d => bk d = k), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
          (getP pA (k + 512).toNat : ℝ) / (SC : ℝ)) ∧
      (∀ k ∈ IccBk,
        ∑ d ∈ Ds.filter (fun d => bk d = k), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
          (getP pB (k + 512).toNat : ℝ) / (SC : ℝ))) :
    ValidShiftBucket βD s bk (pA, pB) := h

theorem validShiftBucket_neg_of_pos {βD : ℝ} {s : ℤ} {bkPos : ℤ → ℤ} {p : ℕ × ℕ}
    (h : ValidShiftBucket βD s bkPos p) :
    ValidShiftBucket βD (-s) (fun d => bkPos (d - s)) (p.2, p.1) := by
  rcases h with ⟨hmem, hA, hB⟩
  refine ⟨fun d hd => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rcases Finset.mem_filter.mp hd with ⟨h1, h2⟩
    exact hmem (d - s) (Finset.mem_filter.mpr ⟨by simpa [sub_eq_add_neg] using h2, by simpa using h1⟩)
  · have hbij : ∑ d ∈ ((M1 - M1).filter fun d => d + (-s) ∈ M1 - M1).filter (fun d => bkPos (d - s) = k),
          Real.exp (-βD * (cD1Nat d : ℝ)) =
        ∑ d' ∈ ((M1 - M1).filter fun d' => d' + s ∈ M1 - M1).filter (fun d' => bkPos d' = k),
          Real.exp (-βD * (cD1Nat (d' + s) : ℝ)) := by
      refine Finset.sum_bij (fun d _ => d - s) ?_ ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hD, hbk⟩
        rcases Finset.mem_filter.mp hD with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [sub_eq_add_neg] using h2, by simpa using h1⟩, hbk⟩
      · intro d1 _ d2 _ heq; omega
      · intro d' hd'
        rcases Finset.mem_filter.mp hd' with ⟨hD, hbk⟩
        rcases Finset.mem_filter.mp hD with ⟨h1, h2⟩
        exact ⟨d' + s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩, by simpa using hbk⟩, by ring⟩
      · intro d _; rw [sub_add_cancel]
    rw [hbij]; exact hB k hk
  · have hbij : ∑ d ∈ ((M1 - M1).filter fun d => d + (-s) ∈ M1 - M1).filter (fun d => bkPos (d - s) = k),
          Real.exp (-βD * (cD1Nat (d + (-s)) : ℝ)) =
        ∑ d' ∈ ((M1 - M1).filter fun d' => d' + s ∈ M1 - M1).filter (fun d' => bkPos d' = k),
          Real.exp (-βD * (cD1Nat d' : ℝ)) := by
      refine Finset.sum_bij (fun d _ => d - s) ?_ ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hD, hbk⟩
        rcases Finset.mem_filter.mp hD with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [sub_eq_add_neg] using h2, by simpa using h1⟩, hbk⟩
      · intro d1 _ d2 _ heq; omega
      · intro d' hd'
        rcases Finset.mem_filter.mp hd' with ⟨hD, hbk⟩
        rcases Finset.mem_filter.mp hD with ⟨h1, h2⟩
        exact ⟨d' + s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩, by simpa using hbk⟩, by ring⟩
      · intro d _; rfl
    rw [hbij]; exact hA k hk

theorem validShiftBucket_coarsen {βD : ℝ} {s : ℤ} {bk : ℤ → ℤ} {p : ℕ × ℕ}
    {fac : ℕ} (hfac : 1 ≤ fac) (h : ValidShiftBucket βD s bk p)
    (hok : (coarsenPair fac p).2.2 = true) :
    let q := coarsenPair fac p
    ValidShiftBucket βD s (fun d => bk d / (fac : ℤ)) (q.1, q.2.1) := by
  intro q
  rcases h with ⟨hmem, hA, hB⟩
  rcases coarsenPair_sound hfac p hok with ⟨hcA, hcB⟩
  have hdiv_bd : ∀ k : ℤ, -512 ≤ k → k < 512 → -512 ≤ k / (fac : ℤ) ∧ k / (fac : ℤ) < 512 := by
    intro k h1 h2
    have hfp : (1 : ℤ) ≤ (fac : ℤ) := by exact_mod_cast hfac
    constructor
    · rw [Int.le_ediv_iff_mul_le (by omega)]; nlinarith only [h1, hfp]
    · rw [Int.ediv_lt_iff_lt_mul (by omega)]; nlinarith only [h2, hfp]
  let Ds := (M1 - M1).filter fun d => d + s ∈ M1 - M1
  refine ⟨fun d hd => ?_, fun k' hk' => ?_, fun k' hk' => ?_⟩
  · rcases mem_IccBk_iff.mp (hmem d hd) with ⟨h1, h2⟩
    have := hdiv_bd (bk d) h1 (by omega)
    dsimp only; exact mem_IccBk_iff.mpr ⟨this.1, by omega⟩
  · have hmaps : ∀ d ∈ Ds.filter (fun d => bk d / (fac : ℤ) = k'),
        bk d ∈ IccBk.filter (fun k => k / (fac : ℤ) = k') := fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdD, hbk'⟩
      exact Finset.mem_filter.mpr ⟨hmem d hdD, hbk'⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hcA k' hk']
    refine Finset.sum_le_sum fun k hk => ?_
    have hsub : (Ds.filter (fun d => bk d / (fac : ℤ) = k')).filter (fun d => bk d = k) ⊆ Ds.filter (fun d => bk d = k) := by
      intro d hd; rcases Finset.mem_filter.mp hd with ⟨hd1, hbk⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd1).1, hbk⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans
      (hA k (Finset.mem_filter.mp hk).1)
  · have hmaps : ∀ d ∈ Ds.filter (fun d => bk d / (fac : ℤ) = k'),
        bk d ∈ IccBk.filter (fun k => k / (fac : ℤ) = k') := fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdD, hbk'⟩
      exact Finset.mem_filter.mpr ⟨hmem d hdD, hbk'⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hcB k' hk']
    refine Finset.sum_le_sum fun k hk => ?_
    have hsub : (Ds.filter (fun d => bk d / (fac : ℤ) = k')).filter (fun d => bk d = k) ⊆ Ds.filter (fun d => bk d = k) := by
      intro d hd; rcases Finset.mem_filter.mp hd with ⟨hd1, hbk⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd1).1, hbk⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans
      (hB k (Finset.mem_filter.mp hk).1)

theorem pairMinSum_le_of_split {βD : ℝ} {m : ℕ} (s : Fin m → ℤ)
    (bk : Fin m → ℤ → ℤ) (p : Fin m → ℕ × ℕ)
    (hvalid : ∀ j : Fin m, ValidShiftBucket βD (s j) (bk j) (p j))
    (pL pR : ℕ × ℕ) (mT : ℕ)
    (hcomb : ∑ k ∈ Fintype.piFinset (fun _ : Fin m => IccBk),
        (if -(mT : ℤ) ≤ ∑ j : Fin m, k j then
          ∏ j : Fin m, (getP (p j).1 (k j + 512).toNat : ℝ) / (SC : ℝ)
         else
          ∏ j : Fin m, (getP (p j).2 (k j + 512).toNat : ℝ) / (SC : ℝ)) ≤
      ∑ k1 ∈ IccBk, ∑ k2 ∈ IccBk,
        (if -(mT : ℤ) ≤ k1 + k2 then
          ((getP pL.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pR.1 (k2 + 512).toNat : ℝ) / (SC : ℝ))
         else
          ((getP pL.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pR.2 (k2 + 512).toNat : ℝ) / (SC : ℝ)))) :
    pairMinSum βD s ≤ (dotGePair pL pR mT : ℝ) / (SC : ℝ) := by
  rw [pairMinSum_def]
  have h1 := pairwise_min_bucket_bound
    (D := fun j : Fin m => (M1 - M1).filter fun d => d + s j ∈ M1 - M1)
    (a := fun _ d => Real.exp (-βD * (cD1Nat d : ℝ)))
    (b := fun j d => Real.exp (-βD * (cD1Nat (d + s j) : ℝ)))
    (fun _ _ _ => (Real.exp_pos _).le) (fun _ _ _ => (Real.exp_pos _).le)
    bk (fun _ => IccBk)
    (fun j d hd => (hvalid j).1 d hd)
    (fun j k => (getP (p j).1 (k + 512).toNat : ℝ) / (SC : ℝ))
    (fun j k => (getP (p j).2 (k + 512).toNat : ℝ) / (SC : ℝ))
    (fun j k hk => (hvalid j).2.1 k hk)
    (fun j k hk => (hvalid j).2.2 k hk)
    (-(mT : ℤ))
  exact (h1.trans hcomb).trans (dotGePair_sound pL pR mT)

theorem sum_conv_collapse {α : Type*} [DecidableEq α] (S : Finset α)
    (p1 p2 : ℕ × ℕ) (lo1 hi1 lo2 hi2 : ℕ)
    (hok : (convPair p1 p2 lo1 hi1 lo2 hi2).2.2 = true)
    (fA fB : α → ℝ) (hfA : ∀ x ∈ S, 0 ≤ fA x) (hfB : ∀ x ∈ S, 0 ≤ fB x)
    (ksum : α → ℤ) (T : ℤ) :
    let q := convPair p1 p2 lo1 hi1 lo2 hi2
    ∑ x ∈ S, ∑ k1 ∈ IccBk, ∑ k2 ∈ IccBk,
      (if T ≤ ksum x + (k1 + k2) then
        fA x * (((getP p1.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (k2 + 512).toNat : ℝ) / (SC : ℝ)))
       else
        fB x * (((getP p1.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (k2 + 512).toNat : ℝ) / (SC : ℝ)))) ≤
    ∑ x ∈ S, ∑ k ∈ IccBk,
      (if T ≤ ksum x + k then
        fA x * ((getP q.1 (k + 512).toNat : ℝ) / (SC : ℝ))
       else
        fB x * ((getP q.2.1 (k + 512).toNat : ℝ) / (SC : ℝ))) := by
  intro q
  rcases convPair_sound p1 p2 lo1 hi1 lo2 hi2 hok with ⟨hmem, hA, hB⟩
  refine Finset.sum_le_sum fun x hx => ?_
  let K := IccBk
  let NZ := (K ×ˢ K).filter fun u =>
    (getP p1.1 (u.1 + 512).toNat ≠ 0 ∨ getP p1.2 (u.1 + 512).toNat ≠ 0) ∧
    (getP p2.1 (u.2 + 512).toNat ≠ 0 ∨ getP p2.2 (u.2 + 512).toNat ≠ 0)
  have hprod : ∑ k1 ∈ K, ∑ k2 ∈ K,
        (if T ≤ ksum x + (k1 + k2) then
          fA x * (((getP p1.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (k2 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          fB x * (((getP p1.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (k2 + 512).toNat : ℝ) / (SC : ℝ)))) =
      ∑ u ∈ NZ,
        (if T ≤ ksum x + (u.1 + u.2) then
          fA x * (((getP p1.1 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (u.2 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          fB x * (((getP p1.2 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (u.2 + 512).toNat : ℝ) / (SC : ℝ)))) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
    have hz : ¬ ((getP p1.1 (u.1 + 512).toNat ≠ 0 ∨ getP p1.2 (u.1 + 512).toNat ≠ 0) ∧
        (getP p2.1 (u.2 + 512).toNat ≠ 0 ∨ getP p2.2 (u.2 + 512).toNat ≠ 0)) := fun hc =>
      hnot (Finset.mem_filter.mpr ⟨hu, hc⟩)
    by_cases h1 : getP p1.1 (u.1 + 512).toNat = 0 ∧ getP p1.2 (u.1 + 512).toNat = 0
    · simp [h1.1, h1.2]
    · have h2 : getP p2.1 (u.2 + 512).toNat = 0 ∧ getP p2.2 (u.2 + 512).toNat = 0 := by
        have h1ne : getP p1.1 (u.1 + 512).toNat ≠ 0 ∨ getP p1.2 (u.1 + 512).toNat ≠ 0 := by
          by_contra hc; push Not at hc; exact h1 hc
        by_contra h2n
        have h2ne : getP p2.1 (u.2 + 512).toNat ≠ 0 ∨ getP p2.2 (u.2 + 512).toNat ≠ 0 := by
          by_contra hc; push Not at hc; exact h2n hc
        exact hz ⟨h1ne, h2ne⟩
      simp [h2.1, h2.2]
  rw [hprod]
  have hmaps : ∀ u ∈ NZ, u.1 + u.2 ∈ K := fun u hu => by
    rcases Finset.mem_filter.mp hu with ⟨hp, hnz⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact hmem u.1 h1 u.2 h2 hnz
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun k hk => ?_
  have hsub : NZ.filter (fun u => u.1 + u.2 = k) ⊆ (K ×ˢ K).filter (fun u => u.1 + u.2 = k) :=
    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  by_cases hT : T ≤ ksum x + k
  · rw [ite_eq_left hT]
    have hpt : ∀ u ∈ NZ.filter (fun u => u.1 + u.2 = k),
        (if T ≤ ksum x + (u.1 + u.2) then
          fA x * (((getP p1.1 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (u.2 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          fB x * (((getP p1.2 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (u.2 + 512).toNat : ℝ) / (SC : ℝ)))) =
        fA x * (((getP p1.1 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (u.2 + 512).toNat : ℝ) / (SC : ℝ))) := by
      intro u hu; rw [(Finset.mem_filter.mp hu).2, ite_eq_left hT]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hfA x hx)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hA k hk)
  · rw [ite_eq_right hT]
    have hpt : ∀ u ∈ NZ.filter (fun u => u.1 + u.2 = k),
        (if T ≤ ksum x + (u.1 + u.2) then
          fA x * (((getP p1.1 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.1 (u.2 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          fB x * (((getP p1.2 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (u.2 + 512).toNat : ℝ) / (SC : ℝ)))) =
        fB x * (((getP p1.2 (u.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p2.2 (u.2 + 512).toNat : ℝ) / (SC : ℝ))) := by
      intro u hu; rw [(Finset.mem_filter.mp hu).2, ite_eq_right hT]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hfB x hx)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hB k hk)

theorem pairMinSum_shiftV2_2 {βD : ℝ} {bkB bkA : ℤ → ℤ} {pB pA : ℕ × ℕ}
    (hB : ValidShiftBucket βD (paramB : ℤ) bkB pB)
    (hA : ValidShiftBucket βD (-(paramA : ℤ)) bkA pA) (mT : ℕ) :
    pairMinSum βD (shiftV2 2) ≤ (dotGePair pB pA mT : ℝ) / (SC : ℝ) := by
  let bk : Fin 2 → ℤ → ℤ := fun j => if j.val = 0 then bkB else bkA
  let p : Fin 2 → ℕ × ℕ := fun j => if j.val = 0 then pB else pA
  have hval : ∀ j : Fin 2, ValidShiftBucket βD (shiftV2 2 j) (bk j) (p j) := fun j => by
    fin_cases j
    · simpa [shiftV2_def, bk, p] using hB
    · simpa [shiftV2_def, bk, p] using hA
  refine pairMinSum_le_of_split (shiftV2 2) bk p hval pB pA mT ?_
  refine le_of_eq ?_
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun k _ => (k 0, k 1)) ?_ ?_ ?_ ?_
  · intro k hk; exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hk 0, Fintype.mem_piFinset.mp hk 1⟩
  · intro k1 _ k2 _ heq; funext j; fin_cases j
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · intro q hq; rcases Finset.mem_product.mp hq with ⟨h0, h1⟩
    refine ⟨fun j => if j.val = 0 then q.1 else q.2, Fintype.mem_piFinset.mpr fun j => ?_, Prod.ext rfl rfl⟩
    fin_cases j <;> assumption
  · intro k _; simp only [Fin.sum_univ_two, Fin.prod_univ_two, p, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false]

theorem pairMinSum_shiftV2_3 {βD : ℝ} {bkB bk35 bkA : ℤ → ℤ} {pB p35 pA : ℕ × ℕ}
    (hB : ValidShiftBucket βD (paramB : ℤ) bkB pB)
    (h35 : ValidShiftBucket βD 35 bk35 p35)
    (hA : ValidShiftBucket βD (-(paramA : ℤ)) bkA pA)
    (loB hiB lo35 hi35 : ℕ) (hokL : (convPair pB p35 loB hiB lo35 hi35).2.2 = true) (mT : ℕ) :
    let qL := convPair pB p35 loB hiB lo35 hi35
    pairMinSum βD (shiftV2 3) ≤ (dotGePair (qL.1, qL.2.1) pA mT : ℝ) / (SC : ℝ) := by
  intro qL
  let bk : Fin 3 → ℤ → ℤ := fun j => if j.val = 0 then bkB else if j.val = 1 then bk35 else bkA
  let p : Fin 3 → ℕ × ℕ := fun j => if j.val = 0 then pB else if j.val = 1 then p35 else pA
  have hval : ∀ j : Fin 3, ValidShiftBucket βD (shiftV2 3 j) (bk j) (p j) := fun j => by
    fin_cases j
    · simpa [shiftV2_def, bk, p] using hB
    · simpa [shiftV2_def, bk, p] using h35
    · simpa [shiftV2_def, bk, p] using hA
  refine pairMinSum_le_of_split (shiftV2 3) bk p hval (qL.1, qL.2.1) pA mT ?_
  let K := IccBk
  have hbij : ∑ k ∈ Fintype.piFinset (fun _ : Fin 3 => K),
        (if -(mT : ℤ) ≤ ∑ j : Fin 3, k j then
          ∏ j : Fin 3, (getP (p j).1 (k j + 512).toNat : ℝ) / (SC : ℝ)
         else
          ∏ j : Fin 3, (getP (p j).2 (k j + 512).toNat : ℝ) / (SC : ℝ)) =
      ∑ k2 ∈ K, ∑ k0 ∈ K, ∑ k1 ∈ K,
        (if -(mT : ℤ) ≤ k2 + (k0 + k1) then
          ((getP pA.1 (k2 + 512).toNat : ℝ) / (SC : ℝ)) *
            (((getP pB.1 (k0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          ((getP pA.2 (k2 + 512).toNat : ℝ) / (SC : ℝ)) *
            (((getP pB.2 (k0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)))) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => ((k 2, k 0), k 1)) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hk 2, Fintype.mem_piFinset.mp hk 0⟩,
        Fintype.mem_piFinset.mp hk 1⟩
    · intro k1 _ k2 _ heq; funext j; fin_cases j
      · exact congrArg (fun x => x.1.2) heq
      · exact congrArg Prod.snd heq
      · exact congrArg (fun x => x.1.1) heq
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨h01, h2⟩
      rcases Finset.mem_product.mp h01 with ⟨ha, hb⟩
      refine ⟨fun j => if j.val = 0 then q.1.2 else if j.val = 1 then q.2 else q.1.1,
        Fintype.mem_piFinset.mpr fun j => ?_, by ext <;> rfl⟩
      fin_cases j <;> assumption
    · intro k _
      have hs : ∑ j : Fin 3, k j = k 2 + (k 0 + k 1) := by simp [Fin.sum_univ_three]; ring
      have hp1 : ∏ j : Fin 3, (getP (p j).1 (k j + 512).toNat : ℝ) / (SC : ℝ) =
          ((getP pA.1 (k 2 + 512).toNat : ℝ) / (SC : ℝ)) *
          (((getP pB.1 (k 0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.1 (k 1 + 512).toNat : ℝ) / (SC : ℝ))) := by
        simp [Fin.prod_univ_three, p]; ring
      have hp2 : ∏ j : Fin 3, (getP (p j).2 (k j + 512).toNat : ℝ) / (SC : ℝ) =
          ((getP pA.2 (k 2 + 512).toNat : ℝ) / (SC : ℝ)) *
          (((getP pB.2 (k 0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.2 (k 1 + 512).toNat : ℝ) / (SC : ℝ))) := by
        simp [Fin.prod_univ_three, p]; ring
      rw [hs, hp1, hp2]
  rw [hbij]
  have hstep := sum_conv_collapse K pB p35 loB hiB lo35 hi35 hokL
    (fun k2 => (getP pA.1 (k2 + 512).toNat : ℝ) / (SC : ℝ))
    (fun k2 => (getP pA.2 (k2 + 512).toNat : ℝ) / (SC : ℝ))
    (fun _ _ => by positivity) (fun _ _ => by positivity) id (-(mT : ℤ))
  refine hstep.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  dsimp only [qL]; by_cases hle : -(mT : ℤ) ≤ k1 + k2
  · rw [ite_eq_left (show -(mT : ℤ) ≤ id k2 + k1 by dsimp [id]; omega), ite_eq_left hle]; ring
  · rw [ite_eq_right (show ¬(-(mT : ℤ) ≤ id k2 + k1) by dsimp [id]; omega), ite_eq_right hle]; ring

theorem pairMinSum_shiftV2_4 {βD : ℝ} {bkB bk35 bkA : ℤ → ℤ} {pB p35 pA : ℕ × ℕ}
    (hB : ValidShiftBucket βD (paramB : ℤ) bkB pB)
    (h35 : ValidShiftBucket βD 35 bk35 p35)
    (hA : ValidShiftBucket βD (-(paramA : ℤ)) bkA pA)
    (loB hiB lo35 hi35 loA hiA : ℕ)
    (hokL : (convPair pB p35 loB hiB lo35 hi35).2.2 = true)
    (hokR : (convPair p35 pA lo35 hi35 loA hiA).2.2 = true) (mT : ℕ) :
    let qL := convPair pB p35 loB hiB lo35 hi35
    let qR := convPair p35 pA lo35 hi35 loA hiA
    pairMinSum βD (shiftV2 4) ≤ (dotGePair (qL.1, qL.2.1) (qR.1, qR.2.1) mT : ℝ) / (SC : ℝ) := by
  intro qL qR
  let bk : Fin 4 → ℤ → ℤ := fun j => if j.val = 0 then bkB else if j.val = 3 then bkA else bk35
  let p : Fin 4 → ℕ × ℕ := fun j => if j.val = 0 then pB else if j.val = 3 then pA else p35
  have hval : ∀ j : Fin 4, ValidShiftBucket βD (shiftV2 4 j) (bk j) (p j) := fun j => by
    fin_cases j
    · simpa [shiftV2_def, bk, p] using hB
    · simpa [shiftV2_def, bk, p] using h35
    · simpa [shiftV2_def, bk, p] using h35
    · simpa [shiftV2_def, bk, p] using hA
  refine pairMinSum_le_of_split (shiftV2 4) bk p hval (qL.1, qL.2.1) (qR.1, qR.2.1) mT ?_
  let K := IccBk
  have hbij : ∑ k ∈ Fintype.piFinset (fun _ : Fin 4 => K),
        (if -(mT : ℤ) ≤ ∑ j : Fin 4, k j then
          ∏ j : Fin 4, (getP (p j).1 (k j + 512).toNat : ℝ) / (SC : ℝ)
         else
          ∏ j : Fin 4, (getP (p j).2 (k j + 512).toNat : ℝ) / (SC : ℝ)) =
      ∑ x ∈ K ×ˢ K, ∑ k0 ∈ K, ∑ k1 ∈ K,
        (if -(mT : ℤ) ≤ (x.1 + x.2) + (k0 + k1) then
          (((getP p35.1 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (x.2 + 512).toNat : ℝ) / (SC : ℝ))) *
            (((getP pB.1 (k0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          (((getP p35.2 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (x.2 + 512).toNat : ℝ) / (SC : ℝ))) *
            (((getP pB.2 (k0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)))) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (((k 2, k 3), k 0), k 1)) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hk 2, Fintype.mem_piFinset.mp hk 3⟩,
        Fintype.mem_piFinset.mp hk 0⟩, Fintype.mem_piFinset.mp hk 1⟩
    · intro k1 _ k2 _ heq; funext j; fin_cases j
      · exact congrArg (fun x => x.1.2) heq
      · exact congrArg Prod.snd heq
      · exact congrArg (fun x => x.1.1.1) heq
      · exact congrArg (fun x => x.1.1.2) heq
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨h12, h3⟩
      rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
      rcases Finset.mem_product.mp h1 with ⟨ha, hb⟩
      refine ⟨fun j => if j.val = 0 then q.1.2 else if j.val = 1 then q.2 else if j.val = 2 then q.1.1.1 else q.1.1.2,
        Fintype.mem_piFinset.mpr fun j => ?_, by ext <;> rfl⟩
      fin_cases j <;> assumption
    · intro k _
      have hs : ∑ j : Fin 4, k j = (k 2 + k 3) + (k 0 + k 1) := by simp [Fin.sum_univ_four]; ring
      have hp1 : ∏ j : Fin 4, (getP (p j).1 (k j + 512).toNat : ℝ) / (SC : ℝ) =
          (((getP p35.1 (k 2 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (k 3 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP pB.1 (k 0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.1 (k 1 + 512).toNat : ℝ) / (SC : ℝ))) := by
        simp [Fin.prod_univ_four, p]; ring
      have hp2 : ∏ j : Fin 4, (getP (p j).2 (k j + 512).toNat : ℝ) / (SC : ℝ) =
          (((getP p35.2 (k 2 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (k 3 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP pB.2 (k 0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.2 (k 1 + 512).toNat : ℝ) / (SC : ℝ))) := by
        simp [Fin.prod_univ_four, p]; ring
      rw [hs, hp1, hp2]
  rw [hbij]
  have h1 := sum_conv_collapse (K ×ˢ K) pB p35 loB hiB lo35 hi35 hokL
    (fun x => ((getP p35.1 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (x.2 + 512).toNat : ℝ) / (SC : ℝ)))
    (fun x => ((getP p35.2 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (x.2 + 512).toNat : ℝ) / (SC : ℝ)))
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun x => x.1 + x.2) (-(mT : ℤ))
  refine h1.trans ?_
  have hrew : ∑ x ∈ K ×ˢ K, ∑ kL ∈ K,
        (if -(mT : ℤ) ≤ (x.1 + x.2) + kL then
          (((getP p35.1 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (x.2 + 512).toNat : ℝ) / (SC : ℝ))) *
            ((getP qL.1 (kL + 512).toNat : ℝ) / (SC : ℝ))
         else
          (((getP p35.2 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (x.2 + 512).toNat : ℝ) / (SC : ℝ))) *
            ((getP qL.2.1 (kL + 512).toNat : ℝ) / (SC : ℝ))) =
      ∑ kL ∈ K, ∑ k2 ∈ K, ∑ k3 ∈ K,
        (if -(mT : ℤ) ≤ kL + (k2 + k3) then
          ((getP qL.1 (kL + 512).toNat : ℝ) / (SC : ℝ)) *
            (((getP p35.1 (k2 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (k3 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          ((getP qL.2.1 (kL + 512).toNat : ℝ) / (SC : ℝ)) *
            (((getP p35.2 (k2 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (k3 + 512).toNat : ℝ) / (SC : ℝ)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kL _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k3 _ => ?_
    rw [add_comm (k2 + k3) kL]; split_ifs <;> ring
  rw [hrew]
  exact sum_conv_collapse K p35 pA lo35 hi35 loA hiA hokR
    (fun kL => (getP qL.1 (kL + 512).toNat : ℝ) / (SC : ℝ))
    (fun kL => (getP qL.2.1 (kL + 512).toNat : ℝ) / (SC : ℝ))
    (fun _ _ => by positivity) (fun _ _ => by positivity) id (-(mT : ℤ))

theorem pairMinSum_shiftV2_5 {βD : ℝ} {bkB bk35 bkA : ℤ → ℤ} {pB p35 pA : ℕ × ℕ}
    (hB : ValidShiftBucket βD (paramB : ℤ) bkB pB)
    (h35 : ValidShiftBucket βD 35 bk35 p35)
    (hA : ValidShiftBucket βD (-(paramA : ℤ)) bkA pA)
    (loB hiB lo35 hi35 loA hiA loL hiL : ℕ)
    (hokL1 : (convPair pB p35 loB hiB lo35 hi35).2.2 = true)
    (hokR : (convPair p35 pA lo35 hi35 loA hiA).2.2 = true)
    (hokL2 : let qL1 := convPair pB p35 loB hiB lo35 hi35
             (convPair (qL1.1, qL1.2.1) p35 loL hiL lo35 hi35).2.2 = true) (mT : ℕ) :
    let qL1 := convPair pB p35 loB hiB lo35 hi35
    let qL2 := convPair (qL1.1, qL1.2.1) p35 loL hiL lo35 hi35
    let qR := convPair p35 pA lo35 hi35 loA hiA
    pairMinSum βD (shiftV2 5) ≤ (dotGePair (qL2.1, qL2.2.1) (qR.1, qR.2.1) mT : ℝ) / (SC : ℝ) := by
  intro qL1 qL2 qR
  let bk : Fin 5 → ℤ → ℤ := fun j => if j.val = 0 then bkB else if j.val = 4 then bkA else bk35
  let p : Fin 5 → ℕ × ℕ := fun j => if j.val = 0 then pB else if j.val = 4 then pA else p35
  have hval : ∀ j : Fin 5, ValidShiftBucket βD (shiftV2 5 j) (bk j) (p j) := fun j => by
    fin_cases j
    · simpa [shiftV2_def, bk, p] using hB
    · simpa [shiftV2_def, bk, p] using h35
    · simpa [shiftV2_def, bk, p] using h35
    · simpa [shiftV2_def, bk, p] using h35
    · simpa [shiftV2_def, bk, p] using hA
  refine pairMinSum_le_of_split (shiftV2 5) bk p hval (qL2.1, qL2.2.1) (qR.1, qR.2.1) mT ?_
  let K := IccBk
  have hbij : ∑ k ∈ Fintype.piFinset (fun _ : Fin 5 => K),
        (if -(mT : ℤ) ≤ ∑ j : Fin 5, k j then
          ∏ j : Fin 5, (getP (p j).1 (k j + 512).toNat : ℝ) / (SC : ℝ)
         else
          ∏ j : Fin 5, (getP (p j).2 (k j + 512).toNat : ℝ) / (SC : ℝ)) =
      ∑ x ∈ K ×ˢ (K ×ˢ K), ∑ k0 ∈ K, ∑ k1 ∈ K,
        (if -(mT : ℤ) ≤ (x.1 + x.2.1 + x.2.2) + (k0 + k1) then
          (((getP p35.1 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP p35.1 (x.2.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP pA.1 (x.2.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP pB.1 (k0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.1 (k1 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          (((getP p35.2 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP p35.2 (x.2.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP pA.2 (x.2.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP pB.2 (k0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.2 (k1 + 512).toNat : ℝ) / (SC : ℝ)))) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (((k 2, (k 3, k 4)), k 0), k 1)) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hk 2, Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hk 3, Fintype.mem_piFinset.mp hk 4⟩⟩,
        Fintype.mem_piFinset.mp hk 0⟩, Fintype.mem_piFinset.mp hk 1⟩
    · intro k1 _ k2 _ heq; funext j; fin_cases j
      · exact congrArg (fun x => x.1.2) heq
      · exact congrArg Prod.snd heq
      · exact congrArg (fun x => x.1.1.1) heq
      · exact congrArg (fun x => x.1.1.2.1) heq
      · exact congrArg (fun x => x.1.1.2.2) heq
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨h12, h3⟩
      rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
      rcases Finset.mem_product.mp h1 with ⟨ha, hbc⟩
      rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
      refine ⟨fun j => if j.val = 0 then q.1.2 else if j.val = 1 then q.2 else
          if j.val = 2 then q.1.1.1 else if j.val = 3 then q.1.1.2.1 else q.1.1.2.2,
        Fintype.mem_piFinset.mpr fun j => ?_, by ext <;> rfl⟩
      fin_cases j <;> assumption
    · intro k _
      have hs : ∑ j : Fin 5, k j = (k 2 + k 3 + k 4) + (k 0 + k 1) := by simp [Fin.sum_univ_five]; ring
      have hp1 : ∏ j : Fin 5, (getP (p j).1 (k j + 512).toNat : ℝ) / (SC : ℝ) =
          (((getP p35.1 (k 2 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP p35.1 (k 3 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP pA.1 (k 4 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP pB.1 (k 0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.1 (k 1 + 512).toNat : ℝ) / (SC : ℝ))) := by
        simp [Fin.prod_univ_five, p]; ring
      have hp2 : ∏ j : Fin 5, (getP (p j).2 (k j + 512).toNat : ℝ) / (SC : ℝ) =
          (((getP p35.2 (k 2 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP p35.2 (k 3 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP pA.2 (k 4 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP pB.2 (k 0 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.2 (k 1 + 512).toNat : ℝ) / (SC : ℝ))) := by
        simp [Fin.prod_univ_five, p]; ring
      rw [hs, hp1, hp2]
  rw [hbij]
  have h1 := sum_conv_collapse (K ×ˢ (K ×ˢ K)) pB p35 loB hiB lo35 hi35 hokL1
    (fun x => ((getP p35.1 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) *
      ((getP p35.1 (x.2.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (x.2.2 + 512).toNat : ℝ) / (SC : ℝ)))
    (fun x => ((getP p35.2 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) *
      ((getP p35.2 (x.2.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (x.2.2 + 512).toNat : ℝ) / (SC : ℝ)))
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun x => x.1 + x.2.1 + x.2.2) (-(mT : ℤ))
  refine h1.trans ?_
  have hrew1 : ∑ x ∈ K ×ˢ (K ×ˢ K), ∑ kL1 ∈ K,
        (if -(mT : ℤ) ≤ (x.1 + x.2.1 + x.2.2) + kL1 then
          (((getP p35.1 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP p35.1 (x.2.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP pA.1 (x.2.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          ((getP qL1.1 (kL1 + 512).toNat : ℝ) / (SC : ℝ))
         else
          (((getP p35.2 (x.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP p35.2 (x.2.1 + 512).toNat : ℝ) / (SC : ℝ)) *
           ((getP pA.2 (x.2.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          ((getP qL1.2.1 (kL1 + 512).toNat : ℝ) / (SC : ℝ))) =
      ∑ y ∈ K ×ˢ K, ∑ kL1 ∈ K, ∑ k2 ∈ K,
        (if -(mT : ℤ) ≤ (y.1 + y.2) + (kL1 + k2) then
          (((getP p35.1 (y.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (y.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP qL1.1 (kL1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.1 (k2 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          (((getP p35.2 (y.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (y.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          (((getP qL1.2.1 (kL1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP p35.2 (k2 + 512).toNat : ℝ) / (SC : ℝ)))) := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kL1 _ => Finset.sum_congr rfl fun k2 _ => ?_
    have hs : k2 + y.1 + y.2 + kL1 = (y.1 + y.2) + (kL1 + k2) := by ring
    rw [hs]; split_ifs <;> ring
  rw [hrew1]
  have h2 := sum_conv_collapse (K ×ˢ K) (qL1.1, qL1.2.1) p35 loL hiL lo35 hi35 hokL2
    (fun y => ((getP p35.1 (y.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (y.2 + 512).toNat : ℝ) / (SC : ℝ)))
    (fun y => ((getP p35.2 (y.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (y.2 + 512).toNat : ℝ) / (SC : ℝ)))
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun y => y.1 + y.2) (-(mT : ℤ))
  refine h2.trans ?_
  have hrew2 : ∑ y ∈ K ×ˢ K, ∑ kL2 ∈ K,
        (if -(mT : ℤ) ≤ (y.1 + y.2) + kL2 then
          (((getP p35.1 (y.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (y.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          ((getP qL2.1 (kL2 + 512).toNat : ℝ) / (SC : ℝ))
         else
          (((getP p35.2 (y.1 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (y.2 + 512).toNat : ℝ) / (SC : ℝ))) *
          ((getP qL2.2.1 (kL2 + 512).toNat : ℝ) / (SC : ℝ))) =
      ∑ kL2 ∈ K, ∑ k3 ∈ K, ∑ k4 ∈ K,
        (if -(mT : ℤ) ≤ kL2 + (k3 + k4) then
          ((getP qL2.1 (kL2 + 512).toNat : ℝ) / (SC : ℝ)) *
            (((getP p35.1 (k3 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.1 (k4 + 512).toNat : ℝ) / (SC : ℝ)))
         else
          ((getP qL2.2.1 (kL2 + 512).toNat : ℝ) / (SC : ℝ)) *
            (((getP p35.2 (k3 + 512).toNat : ℝ) / (SC : ℝ)) * ((getP pA.2 (k4 + 512).toNat : ℝ) / (SC : ℝ)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kL2 _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k4 _ => ?_
    rw [add_comm (k3 + k4) kL2]; split_ifs <;> ring
  rw [hrew2]
  exact sum_conv_collapse K p35 pA lo35 hi35 loA hiA hokR
    (fun kL2 => (getP qL2.1 (kL2 + 512).toNat : ℝ) / (SC : ℝ))
    (fun kL2 => (getP qL2.2.1 (kL2 + 512).toNat : ℝ) / (SC : ℝ))
    (fun _ _ => by positivity) (fun _ _ => by positivity) id (-(mT : ℤ))

end C3eDual

end
