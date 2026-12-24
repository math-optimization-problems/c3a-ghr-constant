module

public import C3eDual.MasterDiffBound
public import C3eDual.StripCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section

namespace C3eDual

open scoped BigOperators


theorem SC_def : SC = 100000000000000000000000000 := by rfl
theorem SC2_def : SC2 = 1000000000000000000000000000000 := by rfl
theorem cW1_eq : cW1 = paramW1 := by rw [cW1, paramW1_def]
theorem cW2_eq : cW2 = paramW2 := by rw [cW2, paramW2_def]
theorem cU_eq : cU = paramU := by rw [cU, paramU_def]

theorem SC_pos : (0 : ℝ) < (SC : ℝ) := by rw [SC_def]; positivity
theorem SC2_pos : (0 : ℝ) < (SC2 : ℝ) := by rw [SC2_def]; positivity

theorem mulLo_def (a b : ℕ) : mulLo a b = (a * b) / SC := by rfl
theorem mulHi_def (a b : ℕ) : mulHi a b = (a * b + SC - 1) / SC := by rfl
theorem divLo_def (a b : ℕ) : divLo a b = (a * SC) / b := by rfl
theorem divHi_def (a b : ℕ) : divHi a b = (a * SC + b - 1) / b := by rfl

theorem mulLo_le (a b : ℕ) :
    (mulLo a b : ℝ) / (SC : ℝ) ≤ ((a : ℝ) / (SC : ℝ)) * ((b : ℝ) / (SC : ℝ)) := by
  have hnat : mulLo a b * SC ≤ a * b := by rw [mulLo_def]; exact Nat.div_mul_le_self (a * b) SC
  have hr : (mulLo a b : ℝ) * (SC : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  have hSC := SC_pos
  rw [div_mul_div_comm, div_le_div_iff₀ hSC (mul_pos hSC hSC)]
  nlinarith only [hr, hSC]

private theorem nat_le_ceil_div_mul (n : ℕ) {d : ℕ} (hd : 0 < d) : n ≤ ((n + d - 1) / d) * d := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  rw [mul_comm] at h1; omega

theorem le_mulHi (a b : ℕ) :
    ((a : ℝ) / (SC : ℝ)) * ((b : ℝ) / (SC : ℝ)) ≤ (mulHi a b : ℝ) / (SC : ℝ) := by
  have hSC0 : 0 < SC := by rw [SC_def]; omega
  have hnat : a * b ≤ mulHi a b * SC := by rw [mulHi_def]; exact nat_le_ceil_div_mul (a * b) hSC0
  have hr : (a : ℝ) * (b : ℝ) ≤ (mulHi a b : ℝ) * (SC : ℝ) := by exact_mod_cast hnat
  have hSC := SC_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSC hSC) hSC]
  nlinarith only [hr, hSC]

theorem divLo_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (divLo a b : ℝ) / (SC : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hnat : divLo a b * b ≤ a * SC := by rw [divLo_def]; exact Nat.div_mul_le_self (a * SC) b
  have hr : (divLo a b : ℝ) * (b : ℝ) ≤ (a : ℝ) * (SC : ℝ) := by exact_mod_cast hnat
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ SC_pos hb_r]; exact hr

theorem le_divHi (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divHi a b : ℝ) / (SC : ℝ) := by
  have hnat : a * SC ≤ divHi a b * b := by rw [divHi_def]; exact nat_le_ceil_div_mul (a * SC) hb
  have hr : (a : ℝ) * (SC : ℝ) ≤ (divHi a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ hb_r SC_pos]; exact hr


noncomputable def expNegSum : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => expNegSum n x + (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)

private theorem expNegSum_zero (n : ℕ) : expNegSum n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [expNegSum, ih, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div, add_zero]

private theorem hasDerivAt_expNegSum (n : ℕ) (x : ℝ) :
    HasDerivAt (expNegSum (n + 1)) (-expNegSum n x) x := by
  induction n with
  | zero =>
    have hfun : expNegSum 1 = fun t => (1 : ℝ) + (-1 : ℝ) * t / 1 := by
      funext t; simp [expNegSum]
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-1 : ℝ) * t / 1) (0 + (-1 : ℝ) * 1 / 1) x :=
      (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).const_mul (-1 : ℝ)).div_const 1)
    convert h1 using 1
    simp [expNegSum]
  | succ k ih =>
    have hfun : expNegSum (k + 2) = fun t =>
        expNegSum (k + 1) t + (-1 : ℝ) ^ (k + 2) * t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) := by
      funext t; rfl
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (k + 2) * t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))
        ((-1 : ℝ) ^ (k + 2) * (((k + 2 : ℕ) : ℝ) * x ^ (k + 1)) / (Nat.factorial (k + 2) : ℝ)) x :=
      (((hasDerivAt_pow (k + 2) x).const_mul _).div_const _)
    have hsum : HasDerivAt (expNegSum (k + 2))
        (-expNegSum k x + (-1 : ℝ) ^ (k + 2) * (((k + 2 : ℕ) : ℝ) * x ^ (k + 1)) / (Nat.factorial (k + 2) : ℝ)) x := by
      rw [hfun]; exact ih.add hterm
    have hval : -expNegSum k x + (-1 : ℝ) ^ (k + 2) * (((k + 2 : ℕ) : ℝ) * x ^ (k + 1)) / (Nat.factorial (k + 2) : ℝ) =
        -expNegSum (k + 1) x := by
      have hfac : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      simp only [expNegSum]
      rw [hfac, hpow]
      field_simp [hne]
      ring
    rwa [hval] at hsum

theorem expNegSum_bounds (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ expNegSum (2 * m) x ∧ expNegSum (2 * m + 1) x ≤ Real.exp (-x) := by
  have hmono_ge0 : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ t : ℝ, HasDerivAt f (f' t) t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) → ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
    intro f f' hf0 hfd hf' t ht
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hfd y).continuousAt.continuousWithinAt)
        (fun y _ => (hfd y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hfd y).deriv]
          exact hf' y (interior_subset hy))
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    linarith only [this, hf0]
  induction m generalizing x with
  | zero =>
    have h0 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ expNegSum 0 t := fun t ht => by
      have := hmono_ge0 (fun y => (1 : ℝ) - Real.exp (-y)) (fun y => Real.exp (-y))
        (by simp)
        (fun y => by
          have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
            (hasDerivAt_neg y).exp
          have h2 := (hasDerivAt_const y (1 : ℝ)).sub h1
          have hv : 0 - Real.exp (-y) * -1 = Real.exp (-y) := by ring
          rwa [hv] at h2)
        (fun y _ => (Real.exp_pos _).le) t ht
      simp only [expNegSum]; linarith only [this]
    have h1 : ∀ t : ℝ, 0 ≤ t → expNegSum 1 t ≤ Real.exp (-t) := fun t ht => by
      have := hmono_ge0 (fun y => Real.exp (-y) - expNegSum 1 y) (fun y => expNegSum 0 y - Real.exp (-y))
        (by simp [expNegSum])
        (fun y => by
          have ha : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
            (hasDerivAt_neg y).exp
          have hb := hasDerivAt_expNegSum 0 y
          have h2 := ha.sub hb
          have hv : Real.exp (-y) * -1 - -expNegSum 0 y = expNegSum 0 y - Real.exp (-y) := by ring
          rwa [hv] at h2)
        (fun y hy => by linarith only [h0 y hy]) t ht
      linarith only [this]
    exact ⟨h0 x hx, h1 x hx⟩
  | succ k ih =>
    have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ expNegSum (2 * k + 2) t := fun t ht => by
      have := hmono_ge0 (fun y => expNegSum (2 * k + 2) y - Real.exp (-y))
        (fun y => Real.exp (-y) - expNegSum (2 * k + 1) y)
        (by rw [expNegSum_zero, neg_zero, Real.exp_zero, sub_self])
        (fun y => by
          have ha := hasDerivAt_expNegSum (2 * k + 1) y
          have hb : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
            (hasDerivAt_neg y).exp
          have h2 := ha.sub hb
          have hv : -expNegSum (2 * k + 1) y - Real.exp (-y) * -1 = Real.exp (-y) - expNegSum (2 * k + 1) y := by ring
          rwa [hv] at h2)
        (fun y hy => by linarith only [(ih hy).2]) t ht
      linarith only [this]
    have h3 : ∀ t : ℝ, 0 ≤ t → expNegSum (2 * k + 3) t ≤ Real.exp (-t) := fun t ht => by
      have := hmono_ge0 (fun y => Real.exp (-y) - expNegSum (2 * k + 3) y)
        (fun y => expNegSum (2 * k + 2) y - Real.exp (-y))
        (by rw [expNegSum_zero, neg_zero, Real.exp_zero, sub_self])
        (fun y => by
          have ha : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
            (hasDerivAt_neg y).exp
          have hb := hasDerivAt_expNegSum (2 * k + 2) y
          have h2 := ha.sub hb
          have hv : Real.exp (-y) * -1 - -expNegSum (2 * k + 2) y = expNegSum (2 * k + 2) y - Real.exp (-y) := by ring
          rwa [hv] at h2)
        (fun y hy => by linarith only [h2 y hy]) t ht
      linarith only [this]
    exact ⟨by simpa [Nat.mul_succ] using h2 x hx, by simpa [Nat.mul_succ] using h3 x hx⟩

@[expose] def expFpLoop (p q : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (SC2, SC2, SC2, SC2, 0, 0)
  | k + 1 =>
    match expFpLoop p q k with
    | (tlo, thi, pelo, pehi, polo, pohi) =>
      let d := q * (k + 1)
      let tlo' := (tlo * p) / d
      let thi' := (thi * p + d - 1) / d
      if (k + 1) % 2 = 0 then
        (tlo', thi', pelo + tlo', pehi + thi', polo, pohi)
      else
        (tlo', thi', pelo, pehi, polo + tlo', pohi + thi')

@[expose] def expFpLo (p q m : ℕ) : ℕ :=
  match expFpLoop p q (2 * m + 1) with
  | (_, _, pelo, _, _, pohi) => (pelo - pohi) / 10000

@[expose] def expFpHi (p q m : ℕ) : ℕ :=
  match expFpLoop p q (2 * m) with
  | (_, _, _, pehi, polo, _) => (pehi - polo + 9999) / 10000

theorem expFpLo_def (p q m : ℕ) :
    expFpLo p q m = ((expFpLoop p q (2 * m + 1)).2.2.1 - (expFpLoop p q (2 * m + 1)).2.2.2.2.2) / 10000 := by
  rfl

theorem expFpHi_def (p q m : ℕ) :
    expFpHi p q m = ((expFpLoop p q (2 * m)).2.2.2.1 - (expFpLoop p q (2 * m)).2.2.2.2.1 + 9999) / 10000 := by
  rfl

private theorem expFpLoop_sound (p : ℕ) {q : ℕ} (hq : 0 < q) (k : ℕ) :
    let st := expFpLoop p q k
    let x : ℝ := (p : ℝ) / (q : ℝ)
    (st.1 : ℝ) / (SC2 : ℝ) ≤ x ^ k / (Nat.factorial k : ℝ) ∧
    x ^ k / (Nat.factorial k : ℝ) ≤ (st.2.1 : ℝ) / (SC2 : ℝ) ∧
    ((st.2.2.1 : ℝ) - (st.2.2.2.2.2 : ℝ)) / (SC2 : ℝ) ≤ expNegSum k x ∧
    expNegSum k x ≤ ((st.2.2.2.1 : ℝ) - (st.2.2.2.2.1 : ℝ)) / (SC2 : ℝ) := by
  have hSC2 := SC2_pos
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  induction k with
  | zero =>
    simp only [expFpLoop, expNegSum, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.cast_zero, sub_zero, div_self hSC2.ne', le_refl, and_self]
  | succ n ih =>
    rcases hst : expFpLoop p q n with ⟨tlo, thi, pelo, pehi, polo, pohi⟩
    rw [hst] at ih
    rcases ih with ⟨htlo, hthi, hslo, hshi⟩
    set x : ℝ := (p : ℝ) / (q : ℝ)
    set d : ℕ := q * (n + 1)
    have hd_pos : 0 < d := Nat.mul_pos hq (Nat.succ_pos n)
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hstep_eq : x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) =
        (x ^ n / (Nat.factorial n : ℝ)) * ((p : ℝ) / (d : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ]
      have hd_cast : (d : ℝ) = (q : ℝ) * ((n + 1 : ℕ) : ℝ) := by dsimp only [d]; push_cast; ring
      rw [hd_cast]; dsimp only [x]
      have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hq_r.ne', hfac_ne, hn1_ne]
    have htlo' : (((tlo * p) / d : ℕ) : ℝ) / (SC2 : ℝ) ≤ x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      have hnat : ((tlo * p) / d) * d ≤ tlo * p := Nat.div_mul_le_self _ _
      have hr : (((tlo * p) / d : ℕ) : ℝ) * (d : ℝ) ≤ (tlo : ℝ) * (p : ℝ) := by exact_mod_cast hnat
      have h1 : (((tlo * p) / d : ℕ) : ℝ) / (SC2 : ℝ) ≤ ((tlo : ℝ) / (SC2 : ℝ)) * ((p : ℝ) / (d : ℝ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hSC2 (mul_pos hSC2 hd_r)]; nlinarith only [hr, hSC2]
      rw [hstep_eq]
      exact h1.trans (mul_le_mul_of_nonneg_right htlo (by positivity))
    have hthi' : x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤ (((thi * p + d - 1) / d : ℕ) : ℝ) / (SC2 : ℝ) := by
      have hnat : thi * p ≤ ((thi * p + d - 1) / d) * d := nat_le_ceil_div_mul (thi * p) hd_pos
      have hr : (thi : ℝ) * (p : ℝ) ≤ (((thi * p + d - 1) / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hnat
      have h1 : ((thi : ℝ) / (SC2 : ℝ)) * ((p : ℝ) / (d : ℝ)) ≤ (((thi * p + d - 1) / d : ℕ) : ℝ) / (SC2 : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSC2 hd_r) hSC2]; nlinarith only [hr, hSC2]
      rw [hstep_eq]
      exact (mul_le_mul_of_nonneg_right hthi (by positivity)).trans h1
    dsimp only [expFpLoop]; rw [hst]; dsimp only
    split_ifs with hev
    · have hsign : (-1 : ℝ) ^ (n + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
      refine ⟨htlo', hthi', ?_, ?_⟩
      · simp only [expNegSum, hsign, one_mul, Nat.cast_add]
        have : ((pelo : ℝ) + (((tlo * p) / d : ℕ) : ℝ) - (pohi : ℝ)) / (SC2 : ℝ) =
            ((pelo : ℝ) - (pohi : ℝ)) / (SC2 : ℝ) + (((tlo * p) / d : ℕ) : ℝ) / (SC2 : ℝ) := by ring
        rw [this]; linarith only [hslo, htlo']
      · simp only [expNegSum, hsign, one_mul, Nat.cast_add]
        have : ((pehi : ℝ) + (((thi * p + d - 1) / d : ℕ) : ℝ) - (polo : ℝ)) / (SC2 : ℝ) =
            ((pehi : ℝ) - (polo : ℝ)) / (SC2 : ℝ) + (((thi * p + d - 1) / d : ℕ) : ℝ) / (SC2 : ℝ) := by ring
        rw [this]; linarith only [hshi, hthi']
    · have hodd : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
      have hsign : (-1 : ℝ) ^ (n + 1) = -1 := Odd.neg_one_pow hodd
      refine ⟨htlo', hthi', ?_, ?_⟩
      · simp only [expNegSum, hsign, neg_mul]
        simp only [one_mul, neg_div, Nat.cast_add]
        have : ((pelo : ℝ) - ((pohi : ℝ) + (((thi * p + d - 1) / d : ℕ) : ℝ))) / (SC2 : ℝ) =
            ((pelo : ℝ) - (pohi : ℝ)) / (SC2 : ℝ) - (((thi * p + d - 1) / d : ℕ) : ℝ) / (SC2 : ℝ) := by ring
        rw [this]; linarith only [hslo, hthi']
      · simp only [expNegSum, hsign, neg_mul]
        simp only [one_mul, neg_div, Nat.cast_add]
        have : ((pehi : ℝ) - ((polo : ℝ) + (((tlo * p) / d : ℕ) : ℝ))) / (SC2 : ℝ) =
            ((pehi : ℝ) - (polo : ℝ)) / (SC2 : ℝ) - (((tlo * p) / d : ℕ) : ℝ) / (SC2 : ℝ) := by ring
        rw [this]; linarith only [hshi, htlo']

theorem expFp_bounds (p : ℕ) {q : ℕ} (hq : 0 < q) (m : ℕ)
    (hlo_ok : (expFpLoop p q (2 * m + 1)).2.2.2.2.2 ≤ (expFpLoop p q (2 * m + 1)).2.2.1)
    (hhi_ok : (expFpLoop p q (2 * m)).2.2.2.2.1 ≤ (expFpLoop p q (2 * m)).2.2.2.1) :
    (expFpLo p q m : ℝ) / (SC : ℝ) ≤ Real.exp (-((p : ℝ) / (q : ℝ))) ∧
    Real.exp (-((p : ℝ) / (q : ℝ))) ≤ (expFpHi p q m : ℝ) / (SC : ℝ) := by
  have hx_nn : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by positivity
  have hSC2_eq : (SC2 : ℝ) = 10000 * (SC : ℝ) := by rw [SC_def, SC2_def]; norm_num
  have htb := expNegSum_bounds m hx_nn
  have h1 := (expFpLoop_sound p hq (2 * m + 1)).2.2.1
  have h2 := (expFpLoop_sound p hq (2 * m)).2.2.2
  constructor
  · have hsub_nat : ((expFpLoop p q (2 * m + 1)).2.2.1 - (expFpLoop p q (2 * m + 1)).2.2.2.2.2 : ℕ) * 1 ≤
        (expFpLoop p q (2 * m + 1)).2.2.1 - (expFpLoop p q (2 * m + 1)).2.2.2.2.2 := by omega
    have hdiv : expFpLo p q m * 10000 ≤
        (expFpLoop p q (2 * m + 1)).2.2.1 - (expFpLoop p q (2 * m + 1)).2.2.2.2.2 := by
      rw [expFpLo_def]; exact Nat.div_mul_le_self _ 10000
    have hr : (expFpLo p q m : ℝ) * 10000 ≤
        ((expFpLoop p q (2 * m + 1)).2.2.1 : ℝ) - ((expFpLoop p q (2 * m + 1)).2.2.2.2.2 : ℝ) := by
      have : ((expFpLo p q m * 10000 : ℕ) : ℝ) ≤
          (((expFpLoop p q (2 * m + 1)).2.2.1 - (expFpLoop p q (2 * m + 1)).2.2.2.2.2 : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [Nat.cast_sub hlo_ok] at this; push_cast at this; exact this
    have hle : (expFpLo p q m : ℝ) / (SC : ℝ) ≤
        (((expFpLoop p q (2 * m + 1)).2.2.1 : ℝ) - ((expFpLoop p q (2 * m + 1)).2.2.2.2.2 : ℝ)) / (SC2 : ℝ) := by
      rw [hSC2_eq, div_le_div_iff₀ SC_pos (mul_pos (by norm_num) SC_pos)]
      nlinarith only [hr, SC_pos]
    exact hle.trans (h1.trans htb.2)
  · have hdiv : (expFpLoop p q (2 * m)).2.2.2.1 - (expFpLoop p q (2 * m)).2.2.2.2.1 ≤
        expFpHi p q m * 10000 := by
      rw [expFpHi_def]
      exact nat_le_ceil_div_mul _ (by omega : 0 < 10000)
    have hr : ((expFpLoop p q (2 * m)).2.2.2.1 : ℝ) - ((expFpLoop p q (2 * m)).2.2.2.2.1 : ℝ) ≤
        (expFpHi p q m : ℝ) * 10000 := by
      have : (((expFpLoop p q (2 * m)).2.2.2.1 - (expFpLoop p q (2 * m)).2.2.2.2.1 : ℕ) : ℝ) ≤
          ((expFpHi p q m * 10000 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [Nat.cast_sub hhi_ok] at this; push_cast at this; exact this
    have hle : (((expFpLoop p q (2 * m)).2.2.2.1 : ℝ) - ((expFpLoop p q (2 * m)).2.2.2.2.1 : ℝ)) / (SC2 : ℝ) ≤
        (expFpHi p q m : ℝ) / (SC : ℝ) := by
      rw [hSC2_eq, div_le_div_iff₀ (mul_pos (by norm_num) SC_pos) SC_pos]
      nlinarith only [hr, SC_pos]
    exact htb.1.trans (h2.trans hle)


@[expose] def logFpLoop (a b : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (((a - b) * SC2) / (a + b), ((a - b) * SC2 + (a + b) - 1) / (a + b), 0, 0)
  | j + 1 =>
    match logFpLoop a b j with
    | (plo, phi, slo, shi) =>
      let dj := 2 * j + 1
      let num2 := (a - b) * (a - b)
      let den2 := (a + b) * (a + b)
      ((plo * num2) / den2, (phi * num2 + den2 - 1) / den2,
       slo + (2 * plo) / dj, shi + (2 * phi + dj - 1) / dj)

@[expose] def logFpLo (a b M : ℕ) : ℕ := (logFpLoop a b M).2.2.1

@[expose] def logFpHi (a b M : ℕ) : ℕ :=
  match logFpLoop a b M with
  | (_, phi, _, shi) =>
    let den2 := (a + b) * (a + b)
    shi + (2 * phi * den2 + 4 * a * b - 1) / (4 * a * b)

theorem logFpLo_def (a b M : ℕ) : logFpLo a b M = (logFpLoop a b M).2.2.1 := by rfl
theorem logFpHi_def (a b M : ℕ) :
    logFpHi a b M = (logFpLoop a b M).2.2.2 +
      (2 * (logFpLoop a b M).2.1 * ((a + b) * (a + b)) + 4 * a * b - 1) / (4 * a * b) := by
  rfl

theorem logFp_bounds {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (M : ℕ) :
    (logFpLo a b M : ℝ) / (SC2 : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) ∧
    Real.log ((a : ℝ) / (b : ℝ)) ≤ (logFpHi a b M : ℝ) / (SC2 : ℝ) := by
  have hSC2 := SC2_pos
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hab_pos : 0 < a + b := by omega
  have hab_r : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast hab_pos
  let u : ℝ := (((a - b : ℕ) : ℝ)) / ((a + b : ℕ) : ℝ)
  have hu_eq : u = ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) := by
    dsimp only [u]; rw [Nat.cast_sub hba, Nat.cast_add]
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u < 1 := by
    rw [hu_eq, div_lt_one (by linarith only [ha_r, hb_r])]; linarith only [hb_r]
  have hratio : (1 + u) / (1 - u) = (a : ℝ) / (b : ℝ) := by
    rw [hu_eq]
    have h1 : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith only [ha_r, hb_r]
    field_simp [h1, hb_r.ne']; ring
  have h1mu2 : 1 - u ^ 2 = 4 * (a : ℝ) * (b : ℝ) / (((a + b : ℕ) : ℝ) ^ 2) := by
    rw [hu_eq, Nat.cast_add]
    have h1 : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith only [ha_r, hb_r]
    field_simp [h1]; ring
  have hloop : ∀ k : ℕ,
      let st := logFpLoop a b k
      (st.1 : ℝ) / (SC2 : ℝ) ≤ u ^ (2 * k + 1) ∧
      u ^ (2 * k + 1) ≤ (st.2.1 : ℝ) / (SC2 : ℝ) ∧
      (st.2.2.1 : ℝ) / (SC2 : ℝ) ≤ 2 * ∑ j ∈ Finset.range k, u ^ (2 * j + 1) / (2 * j + 1 : ℝ) ∧
      2 * ∑ j ∈ Finset.range k, u ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤ (st.2.2.2 : ℝ) / (SC2 : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp only [logFpLoop, mul_zero, zero_add, pow_one, Finset.range_zero, Finset.sum_empty,
        mul_zero, Nat.cast_zero, zero_div, le_refl, and_true]
      constructor
      · have hnat : (((a - b) * SC2) / (a + b)) * (a + b) ≤ (a - b) * SC2 := Nat.div_mul_le_self _ _
        have hr : ((((a - b) * SC2) / (a + b) : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) ≤ ((a - b : ℕ) : ℝ) * (SC2 : ℝ) := by
          exact_mod_cast hnat
        dsimp only [u]; rw [div_le_div_iff₀ hSC2 hab_r]; exact hr
      · have hnat : (a - b) * SC2 ≤ (((a - b) * SC2 + (a + b) - 1) / (a + b)) * (a + b) :=
          nat_le_ceil_div_mul ((a - b) * SC2) hab_pos
        have hr : ((a - b : ℕ) : ℝ) * (SC2 : ℝ) ≤ ((((a - b) * SC2 + (a + b) - 1) / (a + b) : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) := by
          exact_mod_cast hnat
        dsimp only [u]; rw [div_le_div_iff₀ hab_r hSC2]; exact hr
    | succ j ih =>
      rcases hst : logFpLoop a b j with ⟨plo, phi, slo, shi⟩
      rw [hst] at ih
      rcases ih with ⟨hplo, hphi, hslo, hshi⟩
      set dj := 2 * j + 1
      set num2 := (a - b) * (a - b)
      set den2 := (a + b) * (a + b)
      have hdj_pos : 0 < dj := by omega
      have hdj_r : (0 : ℝ) < (dj : ℝ) := by exact_mod_cast hdj_pos
      have hden2_pos : 0 < den2 := Nat.mul_pos hab_pos hab_pos
      have hden2_r : (0 : ℝ) < (den2 : ℝ) := by exact_mod_cast hden2_pos
      have hu2 : u ^ 2 = (num2 : ℝ) / (den2 : ℝ) := by
        dsimp only [u, num2, den2]
        rw [div_pow, sq, sq]; push_cast; rfl
      have hpow_step : u ^ (2 * (j + 1) + 1) = u ^ (2 * j + 1) * ((num2 : ℝ) / (den2 : ℝ)) := by
        rw [← hu2, ← pow_add]; congr 1
      have hplo' : (((plo * num2) / den2 : ℕ) : ℝ) / (SC2 : ℝ) ≤ u ^ (2 * (j + 1) + 1) := by
        have hnat : ((plo * num2) / den2) * den2 ≤ plo * num2 := Nat.div_mul_le_self _ _
        have hr : (((plo * num2) / den2 : ℕ) : ℝ) * (den2 : ℝ) ≤ (plo : ℝ) * (num2 : ℝ) := by exact_mod_cast hnat
        have h1 : (((plo * num2) / den2 : ℕ) : ℝ) / (SC2 : ℝ) ≤ ((plo : ℝ) / (SC2 : ℝ)) * ((num2 : ℝ) / (den2 : ℝ)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hSC2 (mul_pos hSC2 hden2_r)]; nlinarith only [hr, hSC2]
        rw [hpow_step]; exact h1.trans (mul_le_mul_of_nonneg_right hplo (by positivity))
      have hphi' : u ^ (2 * (j + 1) + 1) ≤ (((phi * num2 + den2 - 1) / den2 : ℕ) : ℝ) / (SC2 : ℝ) := by
        have hnat : phi * num2 ≤ ((phi * num2 + den2 - 1) / den2) * den2 :=
          nat_le_ceil_div_mul (phi * num2) hden2_pos
        have hr : (phi : ℝ) * (num2 : ℝ) ≤ (((phi * num2 + den2 - 1) / den2 : ℕ) : ℝ) * (den2 : ℝ) := by exact_mod_cast hnat
        have h1 : ((phi : ℝ) / (SC2 : ℝ)) * ((num2 : ℝ) / (den2 : ℝ)) ≤
            (((phi * num2 + den2 - 1) / den2 : ℕ) : ℝ) / (SC2 : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSC2 hden2_r) hSC2]; nlinarith only [hr, hSC2]
        rw [hpow_step]; exact (mul_le_mul_of_nonneg_right hphi (by positivity)).trans h1
      have htlo : (((2 * plo) / dj : ℕ) : ℝ) / (SC2 : ℝ) ≤ 2 * (u ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
        have hnat : ((2 * plo) / dj) * dj ≤ 2 * plo := Nat.div_mul_le_self _ _
        have hr : (((2 * plo) / dj : ℕ) : ℝ) * (dj : ℝ) ≤ 2 * (plo : ℝ) := by exact_mod_cast hnat
        have hdj_eq : (dj : ℝ) = 2 * (j : ℝ) + 1 := by dsimp only [dj]; push_cast; ring
        have h1 : (((2 * plo) / dj : ℕ) : ℝ) / (SC2 : ℝ) ≤ 2 * (((plo : ℝ) / (SC2 : ℝ)) / (dj : ℝ)) := by
          have hrew : 2 * (((plo : ℝ) / (SC2 : ℝ)) / (dj : ℝ)) = (2 * (plo : ℝ)) / ((SC2 : ℝ) * (dj : ℝ)) := by ring
          rw [hrew, div_le_div_iff₀ hSC2 (mul_pos hSC2 hdj_r)]; nlinarith only [hr, hSC2]
        rw [← hdj_eq]
        exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hplo hdj_r.le) (by norm_num))
      have hthi : 2 * (u ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤ (((2 * phi + dj - 1) / dj : ℕ) : ℝ) / (SC2 : ℝ) := by
        have hnat : 2 * phi ≤ ((2 * phi + dj - 1) / dj) * dj := nat_le_ceil_div_mul (2 * phi) hdj_pos
        have hr : 2 * (phi : ℝ) ≤ (((2 * phi + dj - 1) / dj : ℕ) : ℝ) * (dj : ℝ) := by exact_mod_cast hnat
        have hdj_eq : (dj : ℝ) = 2 * (j : ℝ) + 1 := by dsimp only [dj]; push_cast; ring
        have h1 : 2 * (((phi : ℝ) / (SC2 : ℝ)) / (dj : ℝ)) ≤ (((2 * phi + dj - 1) / dj : ℕ) : ℝ) / (SC2 : ℝ) := by
          have hrew : 2 * (((phi : ℝ) / (SC2 : ℝ)) / (dj : ℝ)) = (2 * (phi : ℝ)) / ((SC2 : ℝ) * (dj : ℝ)) := by ring
          rw [hrew, div_le_div_iff₀ (mul_pos hSC2 hdj_r) hSC2]; nlinarith only [hr, hSC2]
        rw [← hdj_eq]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hphi hdj_r.le) (by norm_num)).trans h1
      dsimp only [logFpLoop]; rw [hst]; dsimp only
      refine ⟨hplo', hphi', ?_, ?_⟩
      · rw [Finset.sum_range_succ, mul_add, Nat.cast_add, add_div]
        linarith only [hslo, htlo]
      · rw [Finset.sum_range_succ, mul_add, Nat.cast_add, add_div]
        linarith only [hshi, hthi]
  rcases hloop M with ⟨_, hphiM, hsloM, hshiM⟩
  have hlow := Real.sum_range_le_log_div hu0 hu1 M
  have hhigh := Real.log_div_le_sum_range_add hu0 hu1 M
  rw [hratio] at hlow hhigh
  constructor
  · rw [logFpLo_def]; linarith only [hsloM, hlow]
  · rw [logFpHi_def, Nat.cast_add, add_div]
    set st := logFpLoop a b M
    set den2 := (a + b) * (a + b)
    have h4ab_pos : 0 < 4 * a * b := by positivity
    have h4ab_r : (0 : ℝ) < ((4 * a * b : ℕ) : ℝ) := by exact_mod_cast h4ab_pos
    have htail_nat : 2 * st.2.1 * den2 ≤ ((2 * st.2.1 * den2 + 4 * a * b - 1) / (4 * a * b)) * (4 * a * b) :=
      nat_le_ceil_div_mul (2 * st.2.1 * den2) h4ab_pos
    have htail_r : 2 * (st.2.1 : ℝ) * (den2 : ℝ) ≤
        (((2 * st.2.1 * den2 + 4 * a * b - 1) / (4 * a * b) : ℕ) : ℝ) * ((4 * a * b : ℕ) : ℝ) := by
      exact_mod_cast htail_nat
    have htail_le : 2 * (u ^ (2 * M + 1) / (1 - u ^ 2)) ≤
        (((2 * st.2.1 * den2 + 4 * a * b - 1) / (4 * a * b) : ℕ) : ℝ) / (SC2 : ℝ) := by
      have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith only [hu0, hu1]
      have hden2_eq : (den2 : ℝ) = ((a + b : ℕ) : ℝ) ^ 2 := by dsimp only [den2]; push_cast; ring
      have h4ab_eq : ((4 * a * b : ℕ) : ℝ) = 4 * (a : ℝ) * (b : ℝ) := by push_cast; ring
      have hstep1 : 2 * (u ^ (2 * M + 1) / (1 - u ^ 2)) ≤ 2 * (((st.2.1 : ℝ) / (SC2 : ℝ)) / (1 - u ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hphiM h1mu2_pos.le) (by norm_num)
      refine hstep1.trans ?_
      rw [h1mu2, ← hden2_eq, ← h4ab_eq]
      have hrew : 2 * (((st.2.1 : ℝ) / (SC2 : ℝ)) / (((4 * a * b : ℕ) : ℝ) / (den2 : ℝ))) =
          (2 * (st.2.1 : ℝ) * (den2 : ℝ)) / ((SC2 : ℝ) * ((4 * a * b : ℕ) : ℝ)) := by
        field_simp [hSC2.ne', h4ab_r.ne']
      rw [hrew, div_le_div_iff₀ (mul_pos hSC2 h4ab_r) hSC2]
      nlinarith only [htail_r, hSC2]
    linarith only [hshiM, hhigh, htail_le]


theorem BASE128_eq : BASE128 = 2 ^ 128 := by
  dsimp only [BASE128]; rw [Nat.shiftLeft_eq, one_mul]

theorem getP_eq_div_mod (p i : ℕ) : getP p i = (p / 2 ^ (128 * i)) % 2 ^ 128 := by
  dsimp only [getP, MASK128, BASE128]
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

theorem addP_eq (p i v : ℕ) : addP p i v = p + v * 2 ^ (128 * i) := by
  dsimp only [addP]; rw [Nat.shiftLeft_eq]

theorem getP_zero (i : ℕ) : getP 0 i = 0 := by
  rw [getP_eq_div_mod]; simp

private theorem packSum_lt_pow (M : ℕ) (f : ℕ → ℕ) (hf : ∀ i < M, f i < 2 ^ 128) :
    ∑ i ∈ Finset.range M, f i * 2 ^ (128 * i) < 2 ^ (128 * M) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 : f m + 1 ≤ 2 ^ 128 := hf m (by omega)
    have hpow : 2 ^ (128 * (m + 1)) = 2 ^ 128 * 2 ^ (128 * m) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    calc (∑ i ∈ Finset.range m, f i * 2 ^ (128 * i)) + f m * 2 ^ (128 * m)
        < 2 ^ (128 * m) + f m * 2 ^ (128 * m) := Nat.add_lt_add_right h1 _
      _ = (f m + 1) * 2 ^ (128 * m) := by ring
      _ ≤ 2 ^ 128 * 2 ^ (128 * m) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (128 * (m + 1)) := hpow.symm

theorem getP_packSum (M : ℕ) (f : ℕ → ℕ) (hf : ∀ i < M, f i < 2 ^ 128) (j : ℕ) :
    getP (∑ i ∈ Finset.range M, f i * 2 ^ (128 * i)) j = if j < M then f j else 0 := by
  rw [getP_eq_div_mod]
  by_cases hj : j < M
  · simp only [hj, ite_true]
    have hsplit : ∑ i ∈ Finset.range M, f i * 2 ^ (128 * i) =
        (∑ i ∈ Finset.range j, f i * 2 ^ (128 * i)) + f j * 2 ^ (128 * j) +
        ∑ i ∈ Finset.Ico (j + 1) M, f i * 2 ^ (128 * i) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ M), Finset.sum_range_succ]
    have hhi_eq : ∑ i ∈ Finset.Ico (j + 1) M, f i * 2 ^ (128 * i) =
        2 ^ (128 * j) * (2 ^ 128 * ∑ i ∈ Finset.Ico (j + 1) M, f i * 2 ^ (128 * (i - (j + 1)))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hexp : 128 * i = 128 * j + 128 + 128 * (i - (j + 1)) := by omega
      rw [hexp, Nat.pow_add, Nat.pow_add]; ring
    set Slo := ∑ i ∈ Finset.range j, f i * 2 ^ (128 * i)
    set Q := ∑ i ∈ Finset.Ico (j + 1) M, f i * 2 ^ (128 * (i - (j + 1)))
    have hS : ∑ i ∈ Finset.range M, f i * 2 ^ (128 * i) =
        Slo + 2 ^ (128 * j) * (f j + 2 ^ 128 * Q) := by
      rw [hsplit, hhi_eq]; ring
    have hlo_lt : Slo < 2 ^ (128 * j) := packSum_lt_pow j f fun i hi => hf i (by omega)
    rw [hS, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j hj)]
  · simp only [hj, ite_false]
    have hlt : ∑ i ∈ Finset.range M, f i * 2 ^ (128 * i) < 2 ^ (128 * j) :=
      lt_of_lt_of_le (packSum_lt_pow M f hf) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]


private def powPackSeq (step : ℕ → ℕ) : ℕ → ℕ
  | 0 => SC
  | k + 1 => step (powPackSeq step k)

private theorem powPackStep_eq (step : ℕ → ℕ) (rem : ℕ) :
    ∀ idx acc,
      powPackStep step rem idx (powPackSeq step idx) acc =
      (acc + ∑ j ∈ Finset.range rem, powPackSeq step (idx + 1 + j) * 2 ^ (128 * (idx + 1 + j)),
       powPackSeq step (idx + rem)) := by
  induction rem with
  | zero =>
    intro idx acc
    simp only [powPackStep, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  | succ m ih =>
    intro idx acc
    dsimp only [powPackStep]
    rw [strictNat_eq]
    have hstep : step (powPackSeq step idx) = powPackSeq step (idx + 1) := rfl
    rw [hstep, ih (idx + 1), addP_eq, Finset.sum_range_succ']
    refine Prod.ext ?_ (by dsimp only; exact congrArg (powPackSeq step) (by omega))
    have hshift : ∑ j ∈ Finset.range m, powPackSeq step (idx + 1 + 1 + j) * 2 ^ (128 * (idx + 1 + 1 + j)) =
        ∑ j ∈ Finset.range m, powPackSeq step (idx + 1 + (j + 1)) * 2 ^ (128 * (idx + 1 + (j + 1))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show idx + 1 + 1 + j = idx + 1 + (j + 1) by omega]
    dsimp only
    rw [hshift, Nat.add_zero, Nat.add_assoc, Nat.add_comm (powPackSeq step (idx + 1) * 2 ^ (128 * (idx + 1)))]

private theorem powPackBlocks_eq (step : ℕ → ℕ) (blk : ℕ) :
    ∀ idx acc,
      powPackBlocks step blk idx (powPackSeq step idx) acc =
      (acc + ∑ j ∈ Finset.range (64 * blk), powPackSeq step (idx + 1 + j) * 2 ^ (128 * (idx + 1 + j)),
       powPackSeq step (idx + 64 * blk)) := by
  induction blk with
  | zero =>
    intro idx acc
    simp only [powPackBlocks, Nat.mul_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  | succ m ih =>
    intro idx acc
    dsimp only [powPackBlocks]
    rw [let2s_eq, powPackStep_eq step 64 idx acc]
    dsimp only
    rw [ih (idx + 64)]
    refine Prod.ext ?_ (by dsimp only; exact congrArg (powPackSeq step) (by omega))
    dsimp only
    rw [show 64 * (m + 1) = 64 + 64 * m by omega, Finset.sum_range_add]
    have hshift : ∑ j ∈ Finset.range (64 * m), powPackSeq step (idx + 64 + 1 + j) * 2 ^ (128 * (idx + 64 + 1 + j)) =
        ∑ j ∈ Finset.range (64 * m), powPackSeq step (idx + 1 + (64 + j)) * 2 ^ (128 * (idx + 1 + (64 + j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show idx + 64 + 1 + j = idx + 1 + (64 + j) by omega]
    rw [hshift, Nat.add_assoc]

private theorem buildPowPack_eq (step : ℕ → ℕ) (n : ℕ) :
    buildPowPack step n = ∑ k ∈ Finset.range (n + 1), powPackSeq step k * 2 ^ (128 * k) := by
  have hrhs : ∑ k ∈ Finset.range (n + 1), powPackSeq step k * 2 ^ (128 * k) =
      (∑ x ∈ Finset.range (64 * (n / 64)), powPackSeq step (x + 1) * 2 ^ (128 * (x + 1)) +
       ∑ x ∈ Finset.range (n % 64), powPackSeq step (64 * (n / 64) + x + 1) * 2 ^ (128 * (64 * (n / 64) + x + 1))) +
      powPackSeq step 0 * 2 ^ (128 * 0) := by
    rw [Finset.sum_range_succ']
    have hn : n = 64 * (n / 64) + n % 64 := by omega
    conv_lhs => rw [hn]
    rw [Finset.sum_range_add]
  rw [hrhs]
  dsimp only [buildPowPack]
  rw [let2s_eq]
  have h0 : SC = powPackSeq step 0 := rfl
  rw [h0, powPackBlocks_eq]; dsimp only
  rw [Nat.zero_add, powPackStep_eq]; dsimp only
  have h1 : ∑ j ∈ Finset.range (64 * (n / 64)), powPackSeq step (0 + 1 + j) * 2 ^ (128 * (0 + 1 + j)) =
      ∑ j ∈ Finset.range (64 * (n / 64)), powPackSeq step (j + 1) * 2 ^ (128 * (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 0 + 1 + j = j + 1 by omega]
  have h2 : ∑ j ∈ Finset.range (n % 64), powPackSeq step (64 * (n / 64) + 1 + j) * 2 ^ (128 * (64 * (n / 64) + 1 + j)) =
      ∑ j ∈ Finset.range (n % 64), powPackSeq step (64 * (n / 64) + j + 1) * 2 ^ (128 * (64 * (n / 64) + j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 64 * (n / 64) + 1 + j = 64 * (n / 64) + j + 1 by omega]
  rw [h1, h2, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_assoc, Nat.add_comm (powPackSeq step 0)]

private theorem SC_lt_2_128 : SC < 2 ^ 128 := by rw [SC_def]; decide +kernel

private theorem powPackSeq_le_SC (step : ℕ → ℕ) (hstep : ∀ c ≤ SC, step c ≤ SC) :
    ∀ k, powPackSeq step k ≤ SC := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ m ih => exact hstep _ ih

theorem mulLo_le_SC {c base : ℕ} (hc : c ≤ SC) (hb : base ≤ SC) : mulLo c base ≤ SC := by
  dsimp only [mulLo]
  have hmul : c * base ≤ SC * SC := Nat.mul_le_mul hc hb
  have hSC0 : 0 < SC := by rw [SC_def]; omega
  exact (Nat.div_le_iff_le_mul_add_pred hSC0).mpr (le_trans hmul (Nat.le_add_right _ _))

theorem mulHi_le_right {a b : ℕ} (ha : a ≤ SC) : mulHi a b ≤ b := by
  dsimp only [mulHi]
  have hmul : a * b ≤ SC * b := Nat.mul_le_mul_right b ha
  have hSC0 : 0 < SC := by rw [SC_def]; omega
  have hle : a * b + SC - 1 ≤ SC * b + (SC - 1) := by omega
  exact (Nat.div_le_iff_le_mul_add_pred hSC0).mpr hle

theorem mulHi_le_SC {c base : ℕ} (hc : c ≤ SC) (hb : base ≤ SC) : mulHi c base ≤ SC :=
  (mulHi_le_right hc).trans hb

theorem buildPowHi_le_SC {base : ℕ} (hb : base ≤ SC) (n : ℕ) :
    ∀ k ≤ n, getP (buildPowHi base n) k ≤ SC := by
  let step : ℕ → ℕ := fun c => mulHi c base
  have hle : ∀ k, powPackSeq step k ≤ SC := powPackSeq_le_SC step (fun c hc => mulHi_le_SC hc hb)
  have hlt : ∀ k < n + 1, powPackSeq step k < 2 ^ 128 := fun k _ => lt_of_le_of_lt (hle k) SC_lt_2_128
  intro k hk
  dsimp only [buildPowHi]
  rw [buildPowPack_eq step n, getP_packSum (n + 1) (powPackSeq step) hlt k, ite_eq_left (by omega : k < n + 1)]
  exact hle k

theorem buildPowLo_sound {base : ℕ} {x : ℝ} (hb : base ≤ SC) (hbx : (base : ℝ) / (SC : ℝ) ≤ x) (n : ℕ) :
    ∀ k ≤ n, (getP (buildPowLo base n) k : ℝ) / (SC : ℝ) ≤ x ^ k := by
  have hx_nn : 0 ≤ x := le_trans (by positivity) hbx
  let step : ℕ → ℕ := fun c => mulLo c base
  have hlt : ∀ k < n + 1, powPackSeq step k < 2 ^ 128 := fun k _ =>
    lt_of_le_of_lt (powPackSeq_le_SC step (fun c hc => mulLo_le_SC hc hb) k) SC_lt_2_128
  have hseq : ∀ k, (powPackSeq step k : ℝ) / (SC : ℝ) ≤ x ^ k := by
    intro k
    induction k with
    | zero => dsimp only [powPackSeq]; simp [div_self SC_pos.ne']
    | succ m ih =>
      dsimp only [powPackSeq, step]
      calc (mulLo (powPackSeq step m) base : ℝ) / (SC : ℝ)
          ≤ ((powPackSeq step m : ℝ) / (SC : ℝ)) * ((base : ℝ) / (SC : ℝ)) := mulLo_le _ _
        _ ≤ x ^ m * x := mul_le_mul ih hbx (by positivity) (pow_nonneg hx_nn m)
        _ = x ^ (m + 1) := (pow_succ x m).symm
  intro k hk
  dsimp only [buildPowLo]
  rw [buildPowPack_eq step n, getP_packSum (n + 1) (powPackSeq step) hlt k, ite_eq_left (by omega : k < n + 1)]
  exact hseq k

theorem buildPowHi_sound {base : ℕ} {x : ℝ} (hb : base ≤ SC) (hx0 : 0 ≤ x)
    (hxb : x ≤ (base : ℝ) / (SC : ℝ)) (n : ℕ) :
    ∀ k ≤ n, x ^ k ≤ (getP (buildPowHi base n) k : ℝ) / (SC : ℝ) := by
  let step : ℕ → ℕ := fun c => mulHi c base
  have hlt : ∀ k < n + 1, powPackSeq step k < 2 ^ 128 := fun k _ =>
    lt_of_le_of_lt (powPackSeq_le_SC step (fun c hc => mulHi_le_SC hc hb) k) SC_lt_2_128
  have hseq : ∀ k, x ^ k ≤ (powPackSeq step k : ℝ) / (SC : ℝ) := by
    intro k
    induction k with
    | zero => dsimp only [powPackSeq]; simp [div_self SC_pos.ne']
    | succ m ih =>
      dsimp only [powPackSeq, step]
      calc x ^ (m + 1) = x ^ m * x := pow_succ x m
        _ ≤ ((powPackSeq step m : ℝ) / (SC : ℝ)) * ((base : ℝ) / (SC : ℝ)) :=
              mul_le_mul ih hxb hx0 (by positivity)
        _ ≤ (mulHi (powPackSeq step m) base : ℝ) / (SC : ℝ) := le_mulHi _ _
  intro k hk
  dsimp only [buildPowHi]
  rw [buildPowPack_eq step n, getP_packSum (n + 1) (powPackSeq step) hlt k, ite_eq_left (by omega : k < n + 1)]
  exact hseq k

def range1024 : Finset ℕ := Finset.range 1024
theorem range1024_def : range1024 = Finset.range 1024 := by rfl
theorem mem_range1024_iff {n : ℕ} : n ∈ range1024 ↔ n < 1024 := Finset.mem_range

def IccBk : Finset ℤ := Finset.Icc (-512 : ℤ) 511
theorem IccBk_def : IccBk = Finset.Icc (-512 : ℤ) 511 := by rfl
theorem mem_IccBk_iff {k : ℤ} : k ∈ IccBk ↔ -512 ≤ k ∧ k ≤ 511 := Finset.mem_Icc

end C3eDual

end
