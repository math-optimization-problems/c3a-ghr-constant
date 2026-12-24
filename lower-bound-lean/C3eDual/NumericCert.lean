module

public import C3eDual.BucketCert
import C3eDual.StripB0
import C3eDual.StripB1
import C3eDual.StripB2
import C3eDual.StripB3
import C3eDual.StripA0
import C3eDual.StripA1
import C3eDual.StripA2
import C3eDual.StripA3
import C3eDual.StripT0
import C3eDual.StripT1
import C3eDual.StripT2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section

namespace C3eDual

open scoped Pointwise BigOperators


noncomputable def βS_cert : ℝ := (1 : ℝ) / (100000000000000000 : ℝ)
noncomputable def R_cert : ℝ := (paramRNum : ℝ) / (paramRDen : ℝ)
noncomputable def βD_cert : ℝ := R_cert * βS_cert

theorem βS_cert_pos : 0 < βS_cert := by dsimp only [βS_cert]; positivity
theorem R_cert_gt_one : 1 < R_cert := by
  dsimp only [R_cert]; rw [paramRNum_def, paramRDen_def]; norm_num
theorem βD_cert_pos : 0 < βD_cert := mul_pos (by linarith only [R_cert_gt_one]) βS_cert_pos

private def cWScale : ℕ := 100000000000000000
private def cRNum : ℕ := 1272558363897332140
private def cRDen : ℕ := 1000000000000000000

private def cY1Lo : ℕ := 85144986036512258035765379
private def cY1Hi : ℕ := 85144986036512258035765380
private def cY2Lo : ℕ := 85138804030992085028225695
private def cY2Hi : ℕ := 85138804030992085028225696
private def cSq1Lo : ℕ := 90273789930168018441757145
private def cSq1Hi : ℕ := 90273789930168018441757146
private def cSq2Lo : ℕ := 90269619456012154636232080
private def cSq2Hi : ℕ := 90269619456012154636232081
private def cX1Lo : ℕ := 81493571483561047279311291
private def cX2Lo : ℕ := 81486041967332481247105920

private def cZS1Hi : ℕ := 1340329196934636600054258005
private def cASLo : ℕ := 108259734801393
private def cZD1Lo : ℕ := 2719207781230796026242660114

private def cD2 : ℕ := 1271394620298874
private def cD3 : ℕ := 1882556937176251
private def cD4 : ℕ := 2808202594867197
private def cD5 : ℕ := 4125079861707180
private def cFD2 : ℕ := 1719473871238
private def cFD3 : ℕ := 93631274953
private def cFD4 : ℕ := 5136400256
private def cFD5 : ℕ := 277472783

private def cInv1mx2Lo : ℕ := divLo SC (SC - cX2Lo)

private theorem exp4_check :
    (expFpLoop cW1 cWScale 23).2.2.2.2.2 ≤ (expFpLoop cW1 cWScale 23).2.2.1 ∧
    (expFpLoop cW1 cWScale 22).2.2.2.2.1 ≤ (expFpLoop cW1 cWScale 22).2.2.2.1 ∧
    expFpLo cW1 cWScale 11 = cY1Lo ∧ expFpHi cW1 cWScale 11 = cY1Hi ∧
    (expFpLoop cW2 cWScale 23).2.2.2.2.2 ≤ (expFpLoop cW2 cWScale 23).2.2.1 ∧
    (expFpLoop cW2 cWScale 22).2.2.2.2.1 ≤ (expFpLoop cW2 cWScale 22).2.2.2.1 ∧
    expFpLo cW2 cWScale 11 = cY2Lo ∧ expFpHi cW2 cWScale 11 = cY2Hi ∧
    (expFpLoop (cRNum * cW1) (2 * cRDen * cWScale) 23).2.2.2.2.2 ≤
      (expFpLoop (cRNum * cW1) (2 * cRDen * cWScale) 23).2.2.1 ∧
    (expFpLoop (cRNum * cW1) (2 * cRDen * cWScale) 22).2.2.2.2.1 ≤
      (expFpLoop (cRNum * cW1) (2 * cRDen * cWScale) 22).2.2.2.1 ∧
    expFpLo (cRNum * cW1) (2 * cRDen * cWScale) 11 = cSq1Lo ∧
    expFpHi (cRNum * cW1) (2 * cRDen * cWScale) 11 = cSq1Hi ∧
    (expFpLoop (cRNum * cW2) (2 * cRDen * cWScale) 23).2.2.2.2.2 ≤
      (expFpLoop (cRNum * cW2) (2 * cRDen * cWScale) 23).2.2.1 ∧
    (expFpLoop (cRNum * cW2) (2 * cRDen * cWScale) 22).2.2.2.2.1 ≤
      (expFpLoop (cRNum * cW2) (2 * cRDen * cWScale) 22).2.2.2.1 ∧
    expFpLo (cRNum * cW2) (2 * cRDen * cWScale) 11 = cSq2Lo ∧
    expFpHi (cRNum * cW2) (2 * cRDen * cWScale) 11 = cSq2Hi ∧
    mulLo cSq1Lo cSq1Lo = cX1Lo ∧ mulHi cSq1Hi cSq1Hi = cX1Hi ∧
    mulLo cSq2Lo cSq2Lo = cX2Lo ∧ mulHi cSq2Hi cSq2Hi = cX2Hi := by
  decide +kernel

private theorem y1_bounds :
    (cY1Lo : ℝ) / (SC : ℝ) ≤ Real.exp (-βS_cert * (paramW1 : ℝ)) ∧
    Real.exp (-βS_cert * (paramW1 : ℝ)) ≤ (cY1Hi : ℝ) / (SC : ℝ) := by
  have h := expFp_bounds cW1 (by decide +kernel : 0 < cWScale) 11 exp4_check.1 exp4_check.2.1
  rw [exp4_check.2.2.1, exp4_check.2.2.2.1] at h
  have harg : -((cW1 : ℝ) / (cWScale : ℝ)) = -βS_cert * (paramW1 : ℝ) := by
    rw [cW1_eq]; dsimp only [βS_cert, cWScale]; push_cast; ring
  rwa [harg] at h

private theorem y2_bounds :
    (cY2Lo : ℝ) / (SC : ℝ) ≤ Real.exp (-βS_cert * (paramW2 : ℝ)) ∧
    Real.exp (-βS_cert * (paramW2 : ℝ)) ≤ (cY2Hi : ℝ) / (SC : ℝ) := by
  have h := expFp_bounds cW2 (by decide +kernel : 0 < cWScale) 11 exp4_check.2.2.2.2.1 exp4_check.2.2.2.2.2.1
  rw [exp4_check.2.2.2.2.2.2.1, exp4_check.2.2.2.2.2.2.2.1] at h
  have harg : -((cW2 : ℝ) / (cWScale : ℝ)) = -βS_cert * (paramW2 : ℝ) := by
    rw [cW2_eq]; dsimp only [βS_cert, cWScale]; push_cast; ring
  rwa [harg] at h

private theorem sq1_bounds :
    (cSq1Lo : ℝ) / (SC : ℝ) ≤ Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) ∧
    Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) ≤ (cSq1Hi : ℝ) / (SC : ℝ) := by
  have hc := exp4_check.2.2.2.2.2.2.2.2
  have h := expFp_bounds (cRNum * cW1) (by decide +kernel : 0 < 2 * cRDen * cWScale) 11 hc.1 hc.2.1
  rw [hc.2.2.1, hc.2.2.2.1] at h
  have harg : -(((cRNum * cW1 : ℕ) : ℝ) / ((2 * cRDen * cWScale : ℕ) : ℝ)) = -(βD_cert / 2) * (paramW1 : ℝ) := by
    dsimp only [βD_cert, R_cert, βS_cert]
    dsimp only [cRNum, cRDen, cWScale]
    rw [paramRNum_def, paramRDen_def, cW1_eq]; push_cast; ring
  rwa [harg] at h

private theorem sq2_bounds :
    (cSq2Lo : ℝ) / (SC : ℝ) ≤ Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ∧
    Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ≤ (cSq2Hi : ℝ) / (SC : ℝ) := by
  have hc := exp4_check.2.2.2.2.2.2.2.2.2.2.2.2
  have h := expFp_bounds (cRNum * cW2) (by decide +kernel : 0 < 2 * cRDen * cWScale) 11 hc.1 hc.2.1
  rw [hc.2.2.1, hc.2.2.2.1] at h
  have harg : -(((cRNum * cW2 : ℕ) : ℝ) / ((2 * cRDen * cWScale : ℕ) : ℝ)) = -(βD_cert / 2) * (paramW2 : ℝ) := by
    dsimp only [βD_cert, R_cert, βS_cert]
    dsimp only [cRNum, cRDen, cWScale]
    rw [paramRNum_def, paramRDen_def, cW2_eq]; push_cast; ring
  rwa [harg] at h

private theorem x1_bounds :
    (cX1Lo : ℝ) / (SC : ℝ) ≤ Real.exp (-βD_cert * (paramW1 : ℝ)) ∧
    Real.exp (-βD_cert * (paramW1 : ℝ)) ≤ (cX1Hi : ℝ) / (SC : ℝ) := by
  have hsq : Real.exp (-βD_cert * (paramW1 : ℝ)) =
      Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) * Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc := exp4_check.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hsq]
  constructor
  · rw [← hc.1]
    exact (mulLo_le cSq1Lo cSq1Lo).trans
      (mul_le_mul sq1_bounds.1 sq1_bounds.1 (by positivity) (Real.exp_pos _).le)
  · rw [← hc.2.1]
    exact (mul_le_mul sq1_bounds.2 sq1_bounds.2 (Real.exp_pos _).le (by positivity)).trans
      (le_mulHi cSq1Hi cSq1Hi)

private theorem x2_bounds :
    (cX2Lo : ℝ) / (SC : ℝ) ≤ Real.exp (-βD_cert * (paramW2 : ℝ)) ∧
    Real.exp (-βD_cert * (paramW2 : ℝ)) ≤ (cX2Hi : ℝ) / (SC : ℝ) := by
  have hsq : Real.exp (-βD_cert * (paramW2 : ℝ)) =
      Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) * Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc := exp4_check.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hsq]
  constructor
  · rw [← hc.1]
    exact (mulLo_le cSq2Lo cSq2Lo).trans
      (mul_le_mul sq2_bounds.1 sq2_bounds.1 (by positivity) (Real.exp_pos _).le)
  · rw [← hc.2]
    exact (mul_le_mul sq2_bounds.2 sq2_bounds.2 (Real.exp_pos _).le (by positivity)).trans
      (le_mulHi cSq2Hi cSq2Hi)


private def sumY1Fac (y1p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumY1Fac y1p n + getP y1p (if isGap n then n + 72 else n)

private theorem sumY1Fac_sound {y1 : ℝ} {y1p : ℕ}
    (hy1 : ∀ k ≤ 100, y1 ^ k ≤ (getP y1p k : ℝ) / (SC : ℝ)) :
    ∀ n ≤ 72, ∑ r ∈ Finset.range n, y1 ^ s1Star r ≤ (sumY1Fac y1p n : ℝ) / (SC : ℝ) := by
  intro n hn
  induction n with
  | zero => simp [sumY1Fac]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    dsimp only [sumY1Fac]
    rw [Nat.cast_add, add_div]
    have hlt : (if isGap m then m + 72 else m) ≤ 100 := by
      split_ifs with hg
      · rw [isGap_def] at hg; simp only [Bool.or_eq_true, beq_iff_eq] at hg; omega
      · omega
    have hm : y1 ^ s1Star m ≤ (getP y1p (if isGap m then m + 72 else m) : ℝ) / (SC : ℝ) := by
      rw [s1Star_def]; exact hy1 _ hlt
    linarith only [ih (by omega), hm]

private def checkZSumCertCore (y1pHi y2pLo y2pHi : ℕ) : Bool :=
  let gaps := getP y2pLo 1 + getP y2pLo 2 + getP y2pLo 3 +
    getP y2pLo 6 + getP y2pLo 7 + getP y2pLo 11
  let invY2 := divHi SC (SC - cY2Hi)
  let zs0Hi := invY2 - gaps
  let zs1Fac := sumY1Fac y1pHi 72
  let t304 := divHi (getP y2pHi 304) (SC - cY2Hi)
  let t339 := divHi (getP y2pHi 339) (SC - cY2Hi)
  let fS2 := mulLo (mulLo (getP y2pLo 197) (SC - t304)) (SC - t339)
  decide (gaps ≤ invY2) &&
  decide (mulHi zs1Fac zs0Hi ≤ cZS1Hi) &&
  decide (getP y2pHi 304 + cY2Hi ≤ SC) &&
  decide (t304 ≤ SC) &&
  decide (t339 ≤ SC) &&
  decide (cASLo + 1953 * getP y2pHi 394 ≤ 63 * fS2)

private def checkZSumCert : Bool :=
  strictNat (buildPowHi cY1Hi 100) fun y1pHi =>
  strictNat (buildPowLo cY2Lo 400) fun y2pLo =>
  strictNat (buildPowHi cY2Hi 400) fun y2pHi =>
    checkZSumCertCore y1pHi y2pLo y2pHi

private theorem checkZSumCert_ok : checkZSumCert = true := by decide +kernel

private theorem ZSum_cert_upper_bound_aux (y1pHi y2pLo y2pHi : ℕ)
    (hck : checkZSumCertCore y1pHi y2pLo y2pHi = true)
    (hy1p : ∀ k ≤ 100, Real.exp (-βS_cert * (paramW1 : ℝ)) ^ k ≤ (getP y1pHi k : ℝ) / (SC : ℝ))
    (hy2pLo : ∀ k ≤ 400, (getP y2pLo k : ℝ) / (SC : ℝ) ≤ Real.exp (-βS_cert * (paramW2 : ℝ)) ^ k)
    (hy2pHi : ∀ k ≤ 400, Real.exp (-βS_cert * (paramW2 : ℝ)) ^ k ≤ (getP y2pHi k : ℝ) / (SC : ℝ)) :
    ZSum c3eAlphabet βS_cert ≤
      ((cZS1Hi : ℝ) / (SC : ℝ)) ^ 64 * (1 - (cASLo : ℝ) / (SC : ℝ)) := by
  dsimp only [checkZSumCertCore] at hck
  rcases Bool.and_eq_true_iff.mp hck with ⟨h15, hAS⟩
  rcases Bool.and_eq_true_iff.mp h15 with ⟨h14, ht339_le⟩
  rcases Bool.and_eq_true_iff.mp h14 with ⟨h13, ht304_le⟩
  rcases Bool.and_eq_true_iff.mp h13 with ⟨h12, htail_nat⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hgaps_le, hZS1_nat⟩
  rw [decide_eq_true_eq] at hgaps_le hZS1_nat htail_nat ht304_le ht339_le hAS
  let y1 := Real.exp (-βS_cert * (paramW1 : ℝ))
  let y2 := Real.exp (-βS_cert * (paramW2 : ℝ))
  have hy1_pos : 0 < y1 := Real.exp_pos _
  have hy2_pos : 0 < y2 := Real.exp_pos _
  have h1my2_ge : ((SC - cY2Hi : ℕ) : ℝ) / (SC : ℝ) ≤ 1 - y2 := by
    have hle : cY2Hi ≤ SC := by decide +kernel
    rw [Nat.cast_sub hle, sub_div, div_self SC_pos.ne']
    linarith only [y2_bounds.2]
  have hSCmY2_pos : 0 < SC - cY2Hi := by decide +kernel
  have h1my2_pos : 0 < 1 - y2 := lt_of_lt_of_le (div_pos (by exact_mod_cast hSCmY2_pos) SC_pos) h1my2_ge
  have hinv_le : 1 / (1 - y2) ≤ (divHi SC (SC - cY2Hi) : ℝ) / (SC : ℝ) := by
    have h1 : 1 / (1 - y2) ≤ (SC : ℝ) / ((SC - cY2Hi : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ h1my2_pos (by exact_mod_cast hSCmY2_pos)]
      have hmul := (div_le_iff₀ SC_pos).mp h1my2_ge
      linarith only [hmul]
    exact h1.trans (le_divHi SC hSCmY2_pos)
  have hZS1_le : ZS1 βS_cert ≤ (cZS1Hi : ℝ) / (SC : ℝ) := by
    have hbase := ZS1_upper_bound βS_cert_pos
    have hfac := sumY1Fac_sound hy1p 72 le_rfl
    rw [← range72_def] at hfac
    have hgap_ge : ((getP y2pLo 1 + getP y2pLo 2 + getP y2pLo 3 +
        getP y2pLo 6 + getP y2pLo 7 + getP y2pLo 11 : ℕ) : ℝ) / (SC : ℝ) ≤
        y2 ^ 1 + y2 ^ 2 + y2 ^ 3 + y2 ^ 6 + y2 ^ 7 + y2 ^ 11 := by
      have g1 := hy2pLo 1 (by omega); have g2 := hy2pLo 2 (by omega)
      have g3 := hy2pLo 3 (by omega); have g6 := hy2pLo 6 (by omega)
      have g7 := hy2pLo 7 (by omega); have g11 := hy2pLo 11 (by omega)
      simp only [Nat.cast_add, add_div]; dsimp only [y2]; linarith only [g1, g2, g3, g6, g7, g11]
    have hzs0 : 1 / (1 - y2) - (y2 ^ 1 + y2 ^ 2 + y2 ^ 3 + y2 ^ 6 + y2 ^ 7 + y2 ^ 11) ≤
        ((divHi SC (SC - cY2Hi) - (getP y2pLo 1 + getP y2pLo 2 + getP y2pLo 3 +
          getP y2pLo 6 + getP y2pLo 7 + getP y2pLo 11) : ℕ) : ℝ) / (SC : ℝ) := by
      rw [Nat.cast_sub hgaps_le, sub_div]; linarith only [hinv_le, hgap_ge]
    have hfac_nn : 0 ≤ ∑ r ∈ range72, y1 ^ s1Star r := Finset.sum_nonneg fun _ _ => by positivity
    have hzs0_nn : 0 ≤ 1 / (1 - y2) - (y2 ^ 1 + y2 ^ 2 + y2 ^ 3 + y2 ^ 6 + y2 ^ 7 + y2 ^ 11) := by
      have hZS_pos := ZS1_pos βS_cert
      by_contra hneg; push Not at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hfac_nn hneg.le
      linarith only [hbase, hZS_pos, this]
    have hprod := (mul_le_mul hfac hzs0 hzs0_nn (by positivity)).trans (le_mulHi _ _)
    have hcast : (mulHi (sumY1Fac y1pHi 72) (divHi SC (SC - cY2Hi) - (getP y2pLo 1 + getP y2pLo 2 +
        getP y2pLo 3 + getP y2pLo 6 + getP y2pLo 7 + getP y2pLo 11)) : ℝ) / (SC : ℝ) ≤
        (cZS1Hi : ℝ) / (SC : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hZS1_nat) SC_pos.le
    exact hbase.trans (hprod.trans hcast)
  have htail : y2 ^ 304 ≤ 1 - y2 := by
    have h1 := hy2pHi 304 (by omega)
    have h2 : (getP y2pHi 304 : ℝ) / (SC : ℝ) ≤ ((SC - cY2Hi : ℕ) : ℝ) / (SC : ℝ) := by
      have : getP y2pHi 304 ≤ SC - cY2Hi := Nat.le_sub_of_add_le htail_nat
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) SC_pos.le
    exact h1.trans (h2.trans h1my2_ge)
  have hfb := ZSum_c3eAlphabet_factor_bound βS_cert_pos htail
  have hdiv_y2 : ∀ k ≤ 400, y2 ^ k / (1 - y2) ≤ (divHi (getP y2pHi k) (SC - cY2Hi) : ℝ) / (SC : ℝ) := by
    intro k hk
    have h1 : y2 ^ k / (1 - y2) ≤ (getP y2pHi k : ℝ) / ((SC - cY2Hi : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ h1my2_pos (by exact_mod_cast hSCmY2_pos)]
      have hnum := (le_div_iff₀ SC_pos).mp (hy2pHi k hk)
      have hden := (div_le_iff₀ SC_pos).mp h1my2_ge
      have h1_le : y2 ^ k * ((SC - cY2Hi : ℕ) : ℝ) ≤ ((getP y2pHi k : ℝ) / (SC : ℝ)) * ((SC - cY2Hi : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (hy2pHi k hk) (Nat.cast_nonneg _)
      have h2_le : ((getP y2pHi k : ℝ) / (SC : ℝ)) * ((SC - cY2Hi : ℕ) : ℝ) ≤ (getP y2pHi k : ℝ) * (1 - y2) := by
        have hrew : ((getP y2pHi k : ℝ) / (SC : ℝ)) * ((SC - cY2Hi : ℕ) : ℝ) =
            (getP y2pHi k : ℝ) * (((SC - cY2Hi : ℕ) : ℝ) / (SC : ℝ)) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left h1my2_ge (Nat.cast_nonneg _)
      exact h1_le.trans h2_le
    exact h1.trans (le_divHi _ hSCmY2_pos)
  set t304 := divHi (getP y2pHi 304) (SC - cY2Hi)
  set t339 := divHi (getP y2pHi 339) (SC - cY2Hi)
  have h304_ge : ((SC - t304 : ℕ) : ℝ) / (SC : ℝ) ≤ 1 - y2 ^ 304 / (1 - y2) := by
    rw [Nat.cast_sub ht304_le, sub_div, div_self SC_pos.ne']; linarith only [hdiv_y2 304 (by omega)]
  have h339_ge : ((SC - t339 : ℕ) : ℝ) / (SC : ℝ) ≤ 1 - y2 ^ 339 / (1 - y2) := by
    rw [Nat.cast_sub ht339_le, sub_div, div_self SC_pos.ne']; linarith only [hdiv_y2 339 (by omega)]
  set fS2 := mulLo (mulLo (getP y2pLo 197) (SC - t304)) (SC - t339)
  have hfS2_ge : (fS2 : ℝ) / (SC : ℝ) ≤ y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2)) := by
    have h1 : (mulLo (getP y2pLo 197) (SC - t304) : ℝ) / (SC : ℝ) ≤
        y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) :=
      (mulLo_le _ _).trans (mul_le_mul (hy2pLo 197 (by omega)) h304_ge (by positivity) (by positivity))
    exact (mulLo_le _ _).trans (mul_le_mul h1 h339_ge (by positivity) (le_trans (by positivity) h1))
  have hfac_le : 1 - ((paramL - 1 : ℕ) : ℝ) * (y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2))) +
      (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * y2 ^ 394 ≤ 1 - (cASLo : ℝ) / (SC : ℝ) := by
    rw [paramL_def]
    have h394 := hy2pHi 394 (by omega)
    have hAS_r : (cASLo : ℝ) / (SC : ℝ) + 1953 * ((getP y2pHi 394 : ℝ) / (SC : ℝ)) ≤ 63 * ((fS2 : ℝ) / (SC : ℝ)) := by
      have : (cASLo : ℝ) + 1953 * (getP y2pHi 394 : ℝ) ≤ 63 * (fS2 : ℝ) := by exact_mod_cast hAS
      rw [show (cASLo : ℝ) / (SC : ℝ) + 1953 * ((getP y2pHi 394 : ℝ) / (SC : ℝ)) =
            ((cASLo : ℝ) + 1953 * (getP y2pHi 394 : ℝ)) / (SC : ℝ) by ring,
          show 63 * ((fS2 : ℝ) / (SC : ℝ)) = (63 * (fS2 : ℝ)) / (SC : ℝ) by ring]
      exact div_le_div_of_nonneg_right this SC_pos.le
    norm_num
    linarith only [hfS2_ge, h394, hAS_r]
  have hpow_le : (ZS1 βS_cert) ^ paramL ≤ ((cZS1Hi : ℝ) / (SC : ℝ)) ^ 64 := by
    rw [paramL_def]; exact pow_le_pow_left₀ (ZS1_pos βS_cert).le hZS1_le 64
  have h1mAS_nn : 0 ≤ 1 - (cASLo : ℝ) / (SC : ℝ) := by
    have : (cASLo : ℝ) ≤ (SC : ℝ) := by exact_mod_cast (by decide +kernel : cASLo ≤ SC)
    rw [sub_nonneg, div_le_one SC_pos]; exact this
  have hfac_nn : 0 ≤ 1 - ((paramL - 1 : ℕ) : ℝ) * (y2 ^ 197 * (1 - y2 ^ 304 / (1 - y2)) * (1 - y2 ^ 339 / (1 - y2))) +
      (((paramL - 1) * (paramL - 2) / 2 : ℕ) : ℝ) * y2 ^ 394 := by
    have hZ_pos := ZSum_pos c3eAlphabet βS_cert
    have hZS_p : 0 < (ZS1 βS_cert) ^ paramL := pow_pos (ZS1_pos βS_cert) paramL
    by_contra hneg; push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hZS_p.le hneg.le
    linarith only [hfb, hZ_pos, this]
  exact hfb.trans (mul_le_mul hpow_le hfac_le hfac_nn (by positivity))

private theorem ZSum_cert_upper_bound :
    ZSum c3eAlphabet βS_cert ≤
      ((cZS1Hi : ℝ) / (SC : ℝ)) ^ 64 * (1 - (cASLo : ℝ) / (SC : ℝ)) := by
  have hck : checkZSumCertCore (buildPowHi cY1Hi 100) (buildPowLo cY2Lo 400) (buildPowHi cY2Hi 400) = true := by
    have h := checkZSumCert_ok; dsimp only [checkZSumCert] at h
    rw [strictNat_eq, strictNat_eq, strictNat_eq] at h; exact h
  exact ZSum_cert_upper_bound_aux _ _ _ hck
    (buildPowHi_sound (by decide +kernel : cY1Hi ≤ SC) (Real.exp_pos _).le y1_bounds.2 100)
    (buildPowLo_sound (by decide +kernel : cY2Lo ≤ SC) y2_bounds.1 400)
    (buildPowHi_sound (by decide +kernel : cY2Hi ≤ SC) (Real.exp_pos _).le y2_bounds.2 400)


private def zd1StepF (x2pLo : ℕ) (wa0 wa1 wam1 wam2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, _, am2, am1, a0, a1 => (am2, am1, a0, a1)
  | rem + 1, off, am2, am1, a0, a1 =>
    strictNat (k1B (absD off 154)) fun b0 =>
    strictNat (wa0 + cW2 * b0) fun c0 =>
    strictNat (absD off 225) fun d1 =>
    strictNat (k1B d1) fun b1 =>
    strictNat (wa1 + cW2 * b1) fun c1 =>
    strictNat (absD off 83) fun dm1 =>
    strictNat (k1B dm1) fun bm1 =>
    strictNat (wam1 + cW2 * bm1) fun cm1 =>
    strictNat (absD off 12) fun dm2 =>
    strictNat (k1B dm2) fun bm2 =>
    strictNat (wam2 + cW2 * bm2) fun cm2 =>
    let ka1 : Bool := Nat.ble d1 250 && !Nat.ble c0 c1
    strictNat (cond ka1 c1 c0) fun ca =>
    let kbm1 : Bool := Nat.ble dm1 250 && !Nat.ble ca cm1
    strictNat (cond kbm1 cm1 ca) fun cb =>
    let kcm2 : Bool := Nat.ble dm2 250 && !Nat.ble cb cm2
    Bool.casesOn kcm2
      (Bool.casesOn kbm1
        (Bool.casesOn ka1
          (strictNat (a0 + getP x2pLo b0) fun a0' =>
            zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) am2 am1 a0' a1)
          (strictNat (a1 + getP x2pLo b1) fun a1' =>
            zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) am2 am1 a0 a1'))
        (strictNat (am1 + getP x2pLo bm1) fun am1' =>
          zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) am2 am1' a0 a1))
      (strictNat (am2 + getP x2pLo bm2) fun am2' =>
        zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) am2' am1 a0 a1)

private def zd1BlkF (x2pLo : ℕ) (wa0 wa1 wam1 wam2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, _, am2, am1, a0, a1 => (am2, am1, a0, a1)
  | blk + 1, off, am2, am1, a0, a1 =>
    let4s (zd1StepF x2pLo wa0 wa1 wam1 wam2 64 off am2 am1 a0 a1)
      fun am2' am1' a0' a1' =>
        zd1BlkF x2pLo wa0 wa1 wam1 wam2 blk (off + 64) am2' am1' a0' a1'

private def zd1RowF (x2pLo : ℕ) (wa0 wa1 wam1 wam2 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let4s (zd1BlkF x2pLo wa0 wa1 wam1 wam2 4 0 0 0 0 0) fun am2 am1 a0 a1 =>
    zd1StepF x2pLo wa0 wa1 wam1 wam2 53 256 am2 am1 a0 a1

private def zd1OneR (x1pLo x2pLo x2pHi invLo : ℕ) (r : ℕ) : ℕ :=
  strictNat (k1B r) fun a0 =>
  strictNat (k1B (r + 72)) fun a1 =>
  strictNat (k1B (absD r 72)) fun am1 =>
  strictNat (k1B (absD r 144)) fun am2 =>
  strictNat (cW1 * a0) fun wa0 =>
  strictNat (cW1 * a1) fun wa1 =>
  strictNat (cW1 * am1) fun wam1 =>
  strictNat (cW1 * am2) fun wam2 =>
  let4s (zd1RowF x2pLo wa0 wa1 wam1 wam2) fun s_m2 s_m1 s_0 s_1 =>
    let q3 :=
      mulLo (getP x1pLo am2) s_m2 +
      mulLo (getP x1pLo am1) s_m1 +
      mulLo (getP x1pLo a0) s_0 +
      mulLo (getP x1pLo a1) s_1
    let q4 :=
      if wa0 ≤ wa1 - 71 * cW2 then
        mulLo (getP x1pLo a0) (mulLo (getP x2pLo 155 - getP x2pHi 251) invLo)
      else
        mulLo (getP x1pLo a1) (mulLo (getP x2pLo 84 - getP x2pHi 180) invLo)
    let q5 := mulLo (getP x1pLo a1) (mulLo (getP x2pLo 180 - getP x2pHi 250) invLo)
    let q2 :=
      if wam2 ≤ wam1 + 71 * cW2 ∧ wam2 ≤ wa0 + 142 * cW2 then
        mulLo (getP x1pLo am2) (mulLo (getP x2pLo 13 - getP x2pHi 109) invLo)
      else if wam1 ≤ wa0 + 71 * cW2 then
        mulLo (getP x1pLo am1) (mulLo (getP x2pLo 84 - getP x2pHi 180) invLo)
      else
        mulLo (getP x1pLo a0) (mulLo (getP x2pLo 155 - getP x2pHi 251) invLo)
    let q1 := mulLo (getP x1pLo am2) (mulLo (getP x2pLo 109 - getP x2pHi 251) invLo)
    q3 + q4 + q5 + q2 + q1

private def zd1AllStep (x1pLo x2pLo x2pHi invLo : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, r, acc =>
    strictNat (acc + zd1OneR x1pLo x2pLo x2pHi invLo r) fun acc' =>
      zd1AllStep x1pLo x2pLo x2pHi invLo rem (r + 1) acc'

private def checkZD1CertCore (x1pLo x2pLo x2pHi : ℕ) : Bool :=
  decide (getP x2pHi 251 ≤ getP x2pLo 155) &&
  decide (getP x2pHi 180 ≤ getP x2pLo 84) &&
  decide (getP x2pHi 250 ≤ getP x2pLo 180) &&
  decide (getP x2pHi 109 ≤ getP x2pLo 13) &&
  decide (getP x2pHi 251 ≤ getP x2pLo 109) &&
  decide (cZD1Lo ≤ zd1AllStep x1pLo x2pLo x2pHi cInv1mx2Lo 72 0 0)

private def checkZD1Cert : Bool :=
  strictNat (buildPowLo cX1Lo 250) fun x1pLo =>
  strictNat (buildPowLo cX2Lo 260) fun x2pLo =>
  strictNat (buildPowHi cX2Hi 260) fun x2pHi =>
    checkZD1CertCore x1pLo x2pLo x2pHi

private theorem checkZD1Cert_ok : checkZD1Cert = true := by decide +kernel

private theorem sum_Ico_int_add (f : ℤ → ℝ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ x ∈ Finset.Ico a b, f x) + (∑ x ∈ Finset.Ico b c, f x) = ∑ x ∈ Finset.Ico a c, f x := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
    rw [Finset.mem_Ico] at h1 h2; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega

private theorem k1Inf_le_260_of_le_250 {z : ℤ} (hz : z.natAbs ≤ 250) : k1Inf z ≤ 260 := by
  by_cases h12 : 12 ≤ z.natAbs
  · rw [k1Inf_eq_natAbs_of_ge12 h12]; omega
  · have := k1Inf_le_nineteen_of_lt12 (by omega : z.natAbs < 12); omega

private theorem zd1StepF_succ (x2pLo wa0 wa1 wam1 wam2 rem off am2 am1 a0 a1 : ℕ) :
    zd1StepF x2pLo wa0 wa1 wam1 wam2 (rem + 1) off am2 am1 a0 a1 =
    (let b0 := k1B (absD off 154)
     let c0 := wa0 + cW2 * b0
     let d1 := absD off 225
     let b1 := k1B d1
     let c1 := wa1 + cW2 * b1
     let dm1 := absD off 83
     let bm1 := k1B dm1
     let cm1 := wam1 + cW2 * bm1
     let dm2 := absD off 12
     let bm2 := k1B dm2
     let cm2 := wam2 + cW2 * bm2
     let ka1 : Bool := Nat.ble d1 250 && !Nat.ble c0 c1
     let ca := cond ka1 c1 c0
     let kbm1 : Bool := Nat.ble dm1 250 && !Nat.ble ca cm1
     let cb := cond kbm1 cm1 ca
     let kcm2 : Bool := Nat.ble dm2 250 && !Nat.ble cb cm2
     Bool.casesOn kcm2
       (Bool.casesOn kbm1
         (Bool.casesOn ka1
           (zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) am2 am1 (a0 + getP x2pLo b0) a1)
           (zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) am2 am1 a0 (a1 + getP x2pLo b1)))
         (zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) am2 (am1 + getP x2pLo bm1) a0 a1))
       (zd1StepF x2pLo wa0 wa1 wam1 wam2 rem (off + 1) (am2 + getP x2pLo bm2) am1 a0 a1)) := by
  dsimp only [zd1StepF]
  rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq,
      strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq,
      strictNat_eq]
  cases Nat.ble (absD off 12) 250 && !Nat.ble _ _
  · dsimp only
    cases Nat.ble (absD off 83) 250 && !Nat.ble _ _
    · dsimp only
      cases Nat.ble (absD off 225) 250 && !Nat.ble _ _ <;> dsimp only <;> exact strictNat_eq _ _
    · dsimp only; exact strictNat_eq _ _
  · dsimp only; exact strictNat_eq _ _

private theorem zd1StepF_sound {x1 x2 : ℝ} {x2pLo : ℕ}
    (hx2 : ∀ k ≤ 260, (getP x2pLo k : ℝ) / (SC : ℝ) ≤ x2 ^ k)
    (hx1_nn : 0 ≤ x1) {r : ℕ} :
    ∀ (rem off am2 am1 a0 a1 : ℕ), off + rem ≤ 309 →
      let wa0 := cW1 * k1B r
      let wa1 := cW1 * k1B (r + 72)
      let wam1 := cW1 * k1B (absD r 72)
      let wam2 := cW1 * k1B (absD r 144)
      let res := zd1StepF x2pLo wa0 wa1 wam1 wam2 rem off am2 am1 a0 a1
      ((res.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 144) +
      ((res.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 72) +
      ((res.2.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf (r : ℤ) +
      ((res.2.2.2 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) + 72) ≤
      ((am2 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 144) +
      ((am1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 72) +
      ((a0 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf (r : ℤ) +
      ((a1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) + 72) +
      ∑ q ∈ Finset.Ico (-154 + (off : ℤ)) (-154 + ((off + rem : ℕ) : ℤ)),
        x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
  have ha0 : k1B r = k1Inf (r : ℤ) := by simpa using k1B_eq (r : ℤ)
  have ha1 : k1B (r + 72) = k1Inf ((r : ℤ) + 72) := by
    have : ((r : ℤ) + 72).natAbs = r + 72 := by omega
    rw [← this]; exact k1B_eq _
  have ham1 : k1B (absD r 72) = k1Inf ((r : ℤ) - 72) := by rw [absD_eq]; exact k1B_eq _
  have ham2 : k1B (absD r 144) = k1Inf ((r : ℤ) - 144) := by rw [absD_eq]; exact k1B_eq _
  have hble_and : ∀ (d x y : ℕ), (Nat.ble d 250 && !Nat.ble x y) = true ↔ d ≤ paramU ∧ y < x := by
    intro d x y
    rw [Bool.and_eq_true, Bool.not_eq_true', paramU_def]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(nat_ble_iff _ _).mp h1, ?_⟩
      by_contra hle; rw [(nat_ble_iff _ _).mpr (by omega)] at h2; exact Bool.noConfusion h2
    · rintro ⟨h1, h2⟩
      refine ⟨(nat_ble_iff _ _).mpr h1, ?_⟩
      cases hb : Nat.ble x y
      · rfl
      · have := (nat_ble_iff _ _).mp hb; omega
  intro rem
  induction rem with
  | zero =>
    intro off am2 am1 a0 a1 _
    simp [zd1StepF]
  | succ m ih =>
    intro off am2 am1 a0 a1 hbd
    have hIco : Finset.Ico (-154 + (off : ℤ)) (-154 + ((off + (m + 1) : ℕ) : ℤ)) =
        insert (-154 + (off : ℤ))
          (Finset.Ico (-154 + ((off + 1 : ℕ) : ℤ)) (-154 + (((off + 1) + m : ℕ) : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    have hnot : (-154 + (off : ℤ)) ∉
        Finset.Ico (-154 + ((off + 1 : ℕ) : ℤ)) (-154 + (((off + 1) + m : ℕ) : ℤ)) := by
      simp only [Finset.mem_Ico]; push_cast; omega
    rw [hIco, Finset.sum_insert hnot]
    set q : ℤ := -154 + (off : ℤ)
    have hd0 : absD off 154 = q.natAbs := by rw [absD_eq]; dsimp only [q]; exact congrArg Int.natAbs (by omega)
    have hd1 : absD off 225 = (q - 71).natAbs := by rw [absD_eq]; dsimp only [q]; exact congrArg Int.natAbs (by omega)
    have hdm1 : absD off 83 = (q + 71).natAbs := by rw [absD_eq]; dsimp only [q]; exact congrArg Int.natAbs (by omega)
    have hdm2 : absD off 12 = (q + 142).natAbs := by rw [absD_eq]; dsimp only [q]; exact congrArg Int.natAbs (by omega)
    have hb0 : k1B (absD off 154) = k1Inf q := by rw [hd0, k1B_eq]
    have hb1 : k1B (absD off 225) = k1Inf (q - 71) := by rw [hd1, k1B_eq]
    have hbm1 : k1B (absD off 83) = k1Inf (q + 71) := by rw [hdm1, k1B_eq]
    have hbm2 : k1B (absD off 12) = k1Inf (q + 142) := by rw [hdm2, k1B_eq]
    dsimp only; rw [zd1StepF_succ]; dsimp only
    set c0 := cW1 * k1B r + cW2 * k1B (absD off 154)
    set c1 := cW1 * k1B (r + 72) + cW2 * k1B (absD off 225)
    set cm1 := cW1 * k1B (absD r 72) + cW2 * k1B (absD off 83)
    set cm2 := cW1 * k1B (absD r 144) + cW2 * k1B (absD off 12)
    set ka1 : Bool := Nat.ble (absD off 225) 250 && !Nat.ble c0 c1
    set ca := cond ka1 c1 c0
    set kbm1 : Bool := Nat.ble (absD off 83) 250 && !Nat.ble ca cm1
    set cb := cond kbm1 cm1 ca
    set kcm2 : Bool := Nat.ble (absD off 12) 250 && !Nat.ble cb cm2
    have hc0 : c0 = cDShiftCost r q 0 := by
      dsimp only [c0]; rw [cDShiftCost_def, ha0, hb0, cW1_eq, cW2_eq]
      rw [show (r : ℤ) + 72 * 0 = (r : ℤ) by ring, show q - 71 * 0 = q by ring]
    have hc1 : c1 = cDShiftCost r q 1 := by
      dsimp only [c1]; rw [cDShiftCost_def, ha1, hb1, cW1_eq, cW2_eq]
      rw [show (r : ℤ) + 72 * 1 = (r : ℤ) + 72 by ring, show q - 71 * 1 = q - 71 by ring]
    have hcm1 : cm1 = cDShiftCost r q (-1) := by
      dsimp only [cm1]; rw [cDShiftCost_def, ham1, hbm1, cW1_eq, cW2_eq]
      rw [show (r : ℤ) + 72 * (-1) = (r : ℤ) - 72 by ring, show q - 71 * (-1) = q + 71 by ring]
    have hcm2 : cm2 = cDShiftCost r q (-2) := by
      dsimp only [cm2]; rw [cDShiftCost_def, ham2, hbm2, cW1_eq, cW2_eq]
      rw [show (r : ℤ) + 72 * (-2) = (r : ℤ) - 144 by ring, show q - 71 * (-2) = q + 142 by ring]
    have hbest : bestD1K r q = cond kcm2 (-2) (cond kbm1 (-1) (cond ka1 1 0)) := by
      rw [bestD1K_def]
      dsimp only
      have h1 : (if (q - 71).natAbs ≤ paramU ∧ cDShiftCost r q 1 < cDShiftCost r q 0 then (1 : ℤ) else 0) =
          cond ka1 1 0 := by
        rw [← hd1, ← hc0, ← hc1]
        cases hka : ka1
        · rw [ite_eq_right (fun hp => by dsimp only [ka1] at hka; rw [(hble_and _ _ _).mpr hp] at hka; exact Bool.noConfusion hka)]; rfl
        · rw [ite_eq_left ((hble_and _ _ _).mp hka)]; rfl
      have hca_eq : cDShiftCost r q (cond ka1 1 0) = ca := by
        dsimp only [ca]
        cases ka1
        · exact hc0.symm
        · exact hc1.symm
      have h2 : (if (q + 71).natAbs ≤ paramU ∧ cDShiftCost r q (-1) < ca then (-1 : ℤ) else cond ka1 1 0) =
          cond kbm1 (-1) (cond ka1 1 0) := by
        rw [← hdm1, ← hcm1]
        cases hkb : kbm1
        · rw [ite_eq_right (fun hp => by dsimp only [kbm1] at hkb; rw [(hble_and _ _ _).mpr hp] at hkb; exact Bool.noConfusion hkb)]; rfl
        · rw [ite_eq_left ((hble_and _ _ _).mp hkb)]; rfl
      have hcb_eq : cDShiftCost r q (cond kbm1 (-1) (cond ka1 1 0)) = cb := by
        dsimp only [cb]
        cases kbm1
        · exact hca_eq
        · exact hcm1.symm
      rw [h1, hca_eq, h2, hcb_eq, ← hdm2, ← hcm2]
      cases hkc : kcm2
      · rw [ite_eq_right (fun hp => by dsimp only [kcm2] at hkc; rw [(hble_and _ _ _).mpr hp] at hkc; exact Bool.noConfusion hkc)]; rfl
      · rw [ite_eq_left ((hble_and _ _ _).mp hkc)]; rfl
    cases hkc : kcm2
    · dsimp only
      cases hkb : kbm1
      · dsimp only
        cases hka : ka1
        · dsimp only
          have hbk : bestD1K r q = 0 := by rw [hbest, hkc, hkb, hka]; rfl
          have ih' := ih (off + 1) am2 am1 (a0 + getP x2pLo (k1B (absD off 154))) a1 (by omega)
          dsimp only at ih'
          rw [hb0] at ih' ⊢
          have hq_le : q.natAbs ≤ 250 := by dsimp only [q]; omega
          have hv := hx2 (k1Inf q) (k1Inf_le_260_of_le_250 hq_le)
          have hterm : ((getP x2pLo (k1Inf q) : ℝ) / (SC : ℝ)) * x1 ^ k1Inf (r : ℤ) ≤
              x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
            rw [hbk, show (r : ℤ) + 72 * 0 = (r : ℤ) by ring, show q - 71 * 0 = q by ring,
                mul_comm (x1 ^ k1Inf (r : ℤ))]
            exact mul_le_mul_of_nonneg_right hv (pow_nonneg hx1_nn _)
          rw [Nat.cast_add, add_div] at ih'
          linarith only [ih', hterm]
        · dsimp only
          have hbk : bestD1K r q = 1 := by rw [hbest, hkc, hkb, hka]; rfl
          have ih' := ih (off + 1) am2 am1 a0 (a1 + getP x2pLo (k1B (absD off 225))) (by omega)
          dsimp only at ih'
          rw [hb1] at ih' ⊢
          have hq_le : (q - 71).natAbs ≤ 250 := by
            have := ((hble_and _ _ _).mp hka).1; rw [paramU_def, hd1] at this; exact this
          have hv := hx2 (k1Inf (q - 71)) (k1Inf_le_260_of_le_250 hq_le)
          have hterm : ((getP x2pLo (k1Inf (q - 71)) : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) + 72) ≤
              x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
            rw [hbk, show (r : ℤ) + 72 * 1 = (r : ℤ) + 72 by ring, show q - 71 * 1 = q - 71 by ring,
                mul_comm (x1 ^ k1Inf ((r : ℤ) + 72))]
            exact mul_le_mul_of_nonneg_right hv (pow_nonneg hx1_nn _)
          rw [Nat.cast_add, add_div] at ih'
          linarith only [ih', hterm]
      · dsimp only
        have hbk : bestD1K r q = -1 := by rw [hbest, hkc, hkb]; rfl
        have ih' := ih (off + 1) am2 (am1 + getP x2pLo (k1B (absD off 83))) a0 a1 (by omega)
        dsimp only at ih'
        rw [hbm1] at ih' ⊢
        have hq_le : (q + 71).natAbs ≤ 250 := by
          have := ((hble_and _ _ _).mp hkb).1; rw [paramU_def, hdm1] at this; exact this
        have hv := hx2 (k1Inf (q + 71)) (k1Inf_le_260_of_le_250 hq_le)
        have hterm : ((getP x2pLo (k1Inf (q + 71)) : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 72) ≤
            x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
          rw [hbk, show (r : ℤ) + 72 * (-1) = (r : ℤ) - 72 by ring, show q - 71 * (-1) = q + 71 by ring,
              mul_comm (x1 ^ k1Inf ((r : ℤ) - 72))]
          exact mul_le_mul_of_nonneg_right hv (pow_nonneg hx1_nn _)
        rw [Nat.cast_add, add_div] at ih'
        linarith only [ih', hterm]
    · dsimp only
      have hbk : bestD1K r q = -2 := by rw [hbest, hkc]; rfl
      have ih' := ih (off + 1) (am2 + getP x2pLo (k1B (absD off 12))) am1 a0 a1 (by omega)
      dsimp only at ih'
      rw [hbm2] at ih' ⊢
      have hq_le : (q + 142).natAbs ≤ 250 := by
        have := ((hble_and _ _ _).mp hkc).1; rw [paramU_def, hdm2] at this; exact this
      have hv := hx2 (k1Inf (q + 142)) (k1Inf_le_260_of_le_250 hq_le)
      have hterm : ((getP x2pLo (k1Inf (q + 142)) : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 144) ≤
          x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
        rw [hbk, show (r : ℤ) + 72 * (-2) = (r : ℤ) - 144 by ring, show q - 71 * (-2) = q + 142 by ring,
            mul_comm (x1 ^ k1Inf ((r : ℤ) - 144))]
        exact mul_le_mul_of_nonneg_right hv (pow_nonneg hx1_nn _)
      rw [Nat.cast_add, add_div] at ih'
      linarith only [ih', hterm]

private theorem zd1BlkF_sound {x1 x2 : ℝ} {x2pLo : ℕ}
    (hx2 : ∀ k ≤ 260, (getP x2pLo k : ℝ) / (SC : ℝ) ≤ x2 ^ k)
    (hx1_nn : 0 ≤ x1) {r : ℕ} :
    ∀ (blk off am2 am1 a0 a1 : ℕ), off + 64 * blk ≤ 309 →
      let wa0 := cW1 * k1B r
      let wa1 := cW1 * k1B (r + 72)
      let wam1 := cW1 * k1B (absD r 72)
      let wam2 := cW1 * k1B (absD r 144)
      let res := zd1BlkF x2pLo wa0 wa1 wam1 wam2 blk off am2 am1 a0 a1
      ((res.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 144) +
      ((res.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 72) +
      ((res.2.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf (r : ℤ) +
      ((res.2.2.2 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) + 72) ≤
      ((am2 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 144) +
      ((am1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 72) +
      ((a0 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf (r : ℤ) +
      ((a1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) + 72) +
      ∑ q ∈ Finset.Ico (-154 + (off : ℤ)) (-154 + ((off + 64 * blk : ℕ) : ℤ)),
        x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
  intro blk
  induction blk with
  | zero => intro off am2 am1 a0 a1 _; simp [zd1BlkF]
  | succ b ih =>
    intro off am2 am1 a0 a1 hbd
    dsimp only [zd1BlkF]; rw [let4s_eq]
    have h1 := zd1StepF_sound hx2 hx1_nn (r := r) 64 off am2 am1 a0 a1 (by omega)
    dsimp only at h1
    set p1 := zd1StepF x2pLo (cW1 * k1B r) (cW1 * k1B (r + 72)) (cW1 * k1B (absD r 72))
      (cW1 * k1B (absD r 144)) 64 off am2 am1 a0 a1
    have h2 := ih (off + 64) p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 (by omega)
    dsimp only at h2
    have hsum :
        (∑ q ∈ Finset.Ico (-154 + (off : ℤ)) (-154 + ((off + 64 : ℕ) : ℤ)),
          x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q)) +
        (∑ q ∈ Finset.Ico (-154 + ((off + 64 : ℕ) : ℤ)) (-154 + (((off + 64) + 64 * b : ℕ) : ℤ)),
          x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q)) =
        ∑ q ∈ Finset.Ico (-154 + (off : ℤ)) (-154 + ((off + 64 * (b + 1) : ℕ) : ℤ)),
          x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
      have heq : -154 + (((off + 64) + 64 * b : ℕ) : ℤ) = -154 + ((off + 64 * (b + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [heq]
      exact sum_Ico_int_add
        (fun q => x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q))
        (by push_cast; omega) (by push_cast; omega)
    exact h2.trans ((add_le_add h1 le_rfl).trans_eq (by rw [add_assoc, hsum]))

private theorem zd1RowF_sound {x1 x2 : ℝ} {x2pLo : ℕ}
    (hx2 : ∀ k ≤ 260, (getP x2pLo k : ℝ) / (SC : ℝ) ≤ x2 ^ k)
    (hx1_nn : 0 ≤ x1) {r : ℕ} :
    let wa0 := cW1 * k1B r
    let wa1 := cW1 * k1B (r + 72)
    let wam1 := cW1 * k1B (absD r 72)
    let wam2 := cW1 * k1B (absD r 144)
    let res := zd1RowF x2pLo wa0 wa1 wam1 wam2
    ((res.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 144) +
    ((res.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 72) +
    ((res.2.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf (r : ℤ) +
    ((res.2.2.2 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) + 72) ≤
    ∑ q ∈ Finset.Icc (-154 : ℤ) 154,
      x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
  dsimp only [zd1RowF]; rw [let4s_eq]
  have h1 := zd1BlkF_sound hx2 hx1_nn (r := r) 4 0 0 0 0 0 (by omega)
  dsimp only at h1
  set p1 := zd1BlkF x2pLo (cW1 * k1B r) (cW1 * k1B (r + 72)) (cW1 * k1B (absD r 72))
    (cW1 * k1B (absD r 144)) 4 0 0 0 0 0
  have h2 := zd1StepF_sound hx2 hx1_nn (r := r) 53 256 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 (by omega)
  dsimp only at h2
  have hsum :
      (∑ q ∈ Finset.Ico (-154 + ((0 : ℕ) : ℤ)) (-154 + ((0 + 64 * 4 : ℕ) : ℤ)),
        x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q)) +
      (∑ q ∈ Finset.Ico (-154 + ((256 : ℕ) : ℤ)) (-154 + ((256 + 53 : ℕ) : ℤ)),
        x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q)) =
      ∑ q ∈ Finset.Icc (-154 : ℤ) 154,
        x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
    have h1a : Finset.Ico (-154 + ((0 : ℕ) : ℤ)) (-154 + ((0 + 64 * 4 : ℕ) : ℤ)) = Finset.Ico (-154 : ℤ) 102 := by
      ext x; simp only [Finset.mem_Ico]; omega
    have h2a : Finset.Ico (-154 + ((256 : ℕ) : ℤ)) (-154 + ((256 + 53 : ℕ) : ℤ)) = Finset.Ico (102 : ℤ) 155 := by
      ext x; simp only [Finset.mem_Ico]; omega
    have h3a : Finset.Ico (-154 : ℤ) 155 = Finset.Icc (-154 : ℤ) 154 := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [h1a, h2a, ← h3a]
    exact sum_Ico_int_add
      (fun q => x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q))
      (by omega) (by omega)
  have h0 : ((0 : ℕ) : ℝ) / (SC : ℝ) * x1 ^ k1Inf ((r : ℤ) - 144) +
      ((0 : ℕ) : ℝ) / (SC : ℝ) * x1 ^ k1Inf ((r : ℤ) - 72) +
      ((0 : ℕ) : ℝ) / (SC : ℝ) * x1 ^ k1Inf (r : ℤ) +
      ((0 : ℕ) : ℝ) / (SC : ℝ) * x1 ^ k1Inf ((r : ℤ) + 72) = 0 := by simp
  rw [h0, zero_add] at h1
  exact h2.trans ((add_le_add h1 le_rfl).trans_eq hsum)

private theorem ZD1_cert_lower_bound_aux (x1pLo x2pLo x2pHi : ℕ)
    (hck : checkZD1CertCore x1pLo x2pLo x2pHi = true)
    (hx1p : ∀ k ≤ 250, (getP x1pLo k : ℝ) / (SC : ℝ) ≤ Real.exp (-βD_cert * (paramW1 : ℝ)) ^ k)
    (hx2pLo : ∀ k ≤ 260, (getP x2pLo k : ℝ) / (SC : ℝ) ≤ Real.exp (-βD_cert * (paramW2 : ℝ)) ^ k)
    (hx2pHi : ∀ k ≤ 260, Real.exp (-βD_cert * (paramW2 : ℝ)) ^ k ≤ (getP x2pHi k : ℝ) / (SC : ℝ)) :
    (cZD1Lo : ℝ) / (SC : ℝ) ≤ ZD1 βD_cert := by
  dsimp only [checkZD1CertCore] at hck
  rcases Bool.and_eq_true_iff.mp hck with ⟨h15, hZD_nat⟩
  rcases Bool.and_eq_true_iff.mp h15 with ⟨h14, hd5⟩
  rcases Bool.and_eq_true_iff.mp h14 with ⟨h13, hd4⟩
  rcases Bool.and_eq_true_iff.mp h13 with ⟨h12, hd3⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hd1, hd2⟩
  rw [decide_eq_true_eq] at hd1 hd2 hd3 hd4 hd5 hZD_nat
  let x1 := Real.exp (-βD_cert * (paramW1 : ℝ))
  let x2 := Real.exp (-βD_cert * (paramW2 : ℝ))
  have hx1_pos : 0 < x1 := Real.exp_pos _
  have hx2_pos : 0 < x2 := Real.exp_pos _
  have h1mx2_le : 1 - x2 ≤ ((SC - cX2Lo : ℕ) : ℝ) / (SC : ℝ) := by
    have hle : cX2Lo ≤ SC := by decide +kernel
    rw [Nat.cast_sub hle, sub_div, div_self SC_pos.ne']
    linarith only [x2_bounds.1]
  have hx2_lt1 : x2 < 1 := by
    dsimp only [x2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith only [βD_cert_pos, hw2]
  have h1mx2_pos : 0 < 1 - x2 := by linarith only [hx2_lt1]
  have hSCmX2_pos : 0 < SC - cX2Lo := by decide +kernel
  have hinv_ge : (cInv1mx2Lo : ℝ) / (SC : ℝ) ≤ 1 / (1 - x2) := by
    have h1 : (cInv1mx2Lo : ℝ) / (SC : ℝ) ≤ (SC : ℝ) / ((SC - cX2Lo : ℕ) : ℝ) :=
      divLo_le SC hSCmX2_pos
    have h2 : (SC : ℝ) / ((SC - cX2Lo : ℕ) : ℝ) ≤ 1 / (1 - x2) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hSCmX2_pos) h1mx2_pos]
      have hmul := (le_div_iff₀ SC_pos).mp h1mx2_le
      linarith only [hmul]
    exact h1.trans h2
  have htail_le : ∀ (a : ℤ) (b1 b2 : ℕ), a.natAbs ≤ 220 → b1 ≤ 260 → b2 ≤ 260 →
      getP x2pHi b2 ≤ getP x2pLo b1 →
      (mulLo (getP x1pLo (k1Inf a)) (mulLo (getP x2pLo b1 - getP x2pHi b2) cInv1mx2Lo) : ℝ) / (SC : ℝ) ≤
      x1 ^ k1Inf a * ((x2 ^ b1 - x2 ^ b2) / (1 - x2)) := by
    intro a b1 b2 ha hb1 hb2 hsub
    have hk1a : k1Inf a ≤ 250 := by
      by_cases h12 : 12 ≤ a.natAbs
      · rw [k1Inf_eq_natAbs_of_ge12 h12]; omega
      · have := k1Inf_le_nineteen_of_lt12 (by omega : a.natAbs < 12); omega
    have h1 := hx1p (k1Inf a) hk1a
    have hdiff : ((getP x2pLo b1 - getP x2pHi b2 : ℕ) : ℝ) / (SC : ℝ) ≤ x2 ^ b1 - x2 ^ b2 := by
      rw [Nat.cast_sub hsub, sub_div]; linarith only [hx2pLo b1 hb1, hx2pHi b2 hb2]
    have h2 : (mulLo (getP x2pLo b1 - getP x2pHi b2) cInv1mx2Lo : ℝ) / (SC : ℝ) ≤
        (x2 ^ b1 - x2 ^ b2) / (1 - x2) := by
      rw [div_eq_mul_one_div (x2 ^ b1 - x2 ^ b2)]
      exact (mulLo_le _ _).trans (mul_le_mul hdiff hinv_ge (by positivity) (by linarith only [hdiff, show (0 : ℝ) ≤ ((getP x2pLo b1 - getP x2pHi b2 : ℕ) : ℝ) / (SC : ℝ) by positivity]))
    exact (mulLo_le _ _).trans (mul_le_mul h1 h2 (by positivity) (pow_nonneg hx1_pos.le _))
  have hrow_le : ∀ r < 72,
      (zd1OneR x1pLo x2pLo x2pHi cInv1mx2Lo r : ℝ) / (SC : ℝ) ≤
      (∑ q ∈ Finset.Icc (-154 : ℤ) 154,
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
      x1 ^ k1Inf ((r : ℤ) - 144) * ((x2 ^ 109 - x2 ^ 251) / (1 - x2)) := by
    intro r hr
    have ha0 : k1B r = k1Inf (r : ℤ) := by simpa using k1B_eq (r : ℤ)
    have ha1 : k1B (r + 72) = k1Inf ((r : ℤ) + 72) := by
      have : ((r : ℤ) + 72).natAbs = r + 72 := by omega
      rw [← this]; exact k1B_eq _
    have ham1 : k1B (absD r 72) = k1Inf ((r : ℤ) - 72) := by rw [absD_eq]; exact k1B_eq _
    have ham2 : k1B (absD r 144) = k1Inf ((r : ℤ) - 144) := by rw [absD_eq]; exact k1B_eq _
    have hq3_base := zd1RowF_sound hx2pLo hx1_pos.le (r := r)
    dsimp only at hq3_base
    rw [ha0, ha1, ham1, ham2, cW1_eq] at hq3_base
    have hq3_mul : ∀ (a : ℤ) (v : ℕ), a.natAbs ≤ 220 →
        (mulLo (getP x1pLo (k1Inf a)) v : ℝ) / (SC : ℝ) ≤ ((v : ℝ) / (SC : ℝ)) * x1 ^ k1Inf a := by
      intro a v ha
      have hk1a : k1Inf a ≤ 250 := by
        by_cases h12 : 12 ≤ a.natAbs
        · rw [k1Inf_eq_natAbs_of_ge12 h12]; omega
        · have := k1Inf_le_nineteen_of_lt12 (by omega : a.natAbs < 12); omega
      rw [mul_comm]
      exact (mulLo_le _ _).trans (mul_le_mul_of_nonneg_right (hx1p _ hk1a) (by positivity))
    have hq4 : ((if paramW1 * k1Inf (r : ℤ) ≤ paramW1 * k1Inf ((r : ℤ) + 72) - 71 * paramW2 then
          mulLo (getP x1pLo (k1Inf (r : ℤ))) (mulLo (getP x2pLo 155 - getP x2pHi 251) cInv1mx2Lo)
        else
          mulLo (getP x1pLo (k1Inf ((r : ℤ) + 72))) (mulLo (getP x2pLo 84 - getP x2pHi 180) cInv1mx2Lo) : ℕ) : ℝ) / (SC : ℝ) ≤
        if paramW1 * k1Inf (r : ℤ) ≤ paramW1 * k1Inf ((r : ℤ) + 72) - 71 * paramW2 then
          x1 ^ k1Inf (r : ℤ) * ((x2 ^ 155 - x2 ^ 251) / (1 - x2))
        else
          x1 ^ k1Inf ((r : ℤ) + 72) * ((x2 ^ 84 - x2 ^ 180) / (1 - x2)) := by
      split_ifs
      · exact htail_le (r : ℤ) 155 251 (by omega) (by omega) (by omega) hd1
      · exact htail_le ((r : ℤ) + 72) 84 180 (by omega) (by omega) (by omega) hd2
    have hq5 := htail_le ((r : ℤ) + 72) 180 250 (by omega) (by omega) (by omega) hd3
    have hiff1 : (paramW1 * k1Inf ((r : ℤ) - 144) ≤ paramW1 * k1Inf ((r : ℤ) - 72) + 71 * paramW2 ∧
        paramW1 * k1Inf ((r : ℤ) - 144) ≤ paramW1 * k1Inf (r : ℤ) + 142 * paramW2) ↔
        ((paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * (paramW2 : ℤ) ≤
          min ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ)) (paramW1 * k1Inf (r : ℤ) : ℤ)) := by
      rw [le_min_iff]; omega
    have hiff2 : (paramW1 * k1Inf ((r : ℤ) - 72) ≤ paramW1 * k1Inf (r : ℤ) + 71 * paramW2) ↔
        ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ) ≤ (paramW1 * k1Inf (r : ℤ) : ℤ)) := by
      omega
    have hq2 : ((if paramW1 * k1Inf ((r : ℤ) - 144) ≤ paramW1 * k1Inf ((r : ℤ) - 72) + 71 * paramW2 ∧
              paramW1 * k1Inf ((r : ℤ) - 144) ≤ paramW1 * k1Inf (r : ℤ) + 142 * paramW2 then
          mulLo (getP x1pLo (k1Inf ((r : ℤ) - 144))) (mulLo (getP x2pLo 13 - getP x2pHi 109) cInv1mx2Lo)
        else if paramW1 * k1Inf ((r : ℤ) - 72) ≤ paramW1 * k1Inf (r : ℤ) + 71 * paramW2 then
          mulLo (getP x1pLo (k1Inf ((r : ℤ) - 72))) (mulLo (getP x2pLo 84 - getP x2pHi 180) cInv1mx2Lo)
        else
          mulLo (getP x1pLo (k1Inf (r : ℤ))) (mulLo (getP x2pLo 155 - getP x2pHi 251) cInv1mx2Lo) : ℕ) : ℝ) / (SC : ℝ) ≤
        if (paramW1 * k1Inf ((r : ℤ) - 144) : ℤ) - 142 * (paramW2 : ℤ) ≤
              min ((paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ)) (paramW1 * k1Inf (r : ℤ) : ℤ) then
          x1 ^ k1Inf ((r : ℤ) - 144) * ((x2 ^ 13 - x2 ^ 109) / (1 - x2))
        else if (paramW1 * k1Inf ((r : ℤ) - 72) : ℤ) - 71 * (paramW2 : ℤ) ≤ (paramW1 * k1Inf (r : ℤ) : ℤ) then
          x1 ^ k1Inf ((r : ℤ) - 72) * ((x2 ^ 84 - x2 ^ 180) / (1 - x2))
        else
          x1 ^ k1Inf (r : ℤ) * ((x2 ^ 155 - x2 ^ 251) / (1 - x2)) := by
      simp only [hiff1, hiff2]
      split_ifs
      · exact htail_le ((r : ℤ) - 144) 13 109 (by omega) (by omega) (by omega) hd4
      · exact htail_le ((r : ℤ) - 72) 84 180 (by omega) (by omega) (by omega) hd2
      · exact htail_le (r : ℤ) 155 251 (by omega) (by omega) (by omega) hd1
    have hq1 := htail_le ((r : ℤ) - 144) 109 251 (by omega) (by omega) (by omega) hd5
    have haux : ∀ (res : ℕ × ℕ × ℕ × ℕ),
        ((res.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 144) +
        ((res.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) - 72) +
        ((res.2.2.1 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf (r : ℤ) +
        ((res.2.2.2 : ℝ) / (SC : ℝ)) * x1 ^ k1Inf ((r : ℤ) + 72) ≤
        ∑ q ∈ Finset.Icc (-154 : ℤ) 154,
          x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) →
        (((mulLo (getP x1pLo (k1Inf ((r : ℤ) - 144))) res.1 +
          mulLo (getP x1pLo (k1Inf ((r : ℤ) - 72))) res.2.1 +
          mulLo (getP x1pLo (k1Inf (r : ℤ))) res.2.2.1 +
          mulLo (getP x1pLo (k1Inf ((r : ℤ) + 72))) res.2.2.2) +
          (if paramW1 * k1Inf (r : ℤ) ≤ paramW1 * k1Inf ((r : ℤ) + 72) - 71 * paramW2 then
            mulLo (getP x1pLo (k1Inf (r : ℤ))) (mulLo (getP x2pLo 155 - getP x2pHi 251) cInv1mx2Lo)
          else
            mulLo (getP x1pLo (k1Inf ((r : ℤ) + 72))) (mulLo (getP x2pLo 84 - getP x2pHi 180) cInv1mx2Lo)) +
          mulLo (getP x1pLo (k1Inf ((r : ℤ) + 72))) (mulLo (getP x2pLo 180 - getP x2pHi 250) cInv1mx2Lo) +
          (if paramW1 * k1Inf ((r : ℤ) - 144) ≤ paramW1 * k1Inf ((r : ℤ) - 72) + 71 * paramW2 ∧
                paramW1 * k1Inf ((r : ℤ) - 144) ≤ paramW1 * k1Inf (r : ℤ) + 142 * paramW2 then
            mulLo (getP x1pLo (k1Inf ((r : ℤ) - 144))) (mulLo (getP x2pLo 13 - getP x2pHi 109) cInv1mx2Lo)
          else if paramW1 * k1Inf ((r : ℤ) - 72) ≤ paramW1 * k1Inf (r : ℤ) + 71 * paramW2 then
            mulLo (getP x1pLo (k1Inf ((r : ℤ) - 72))) (mulLo (getP x2pLo 84 - getP x2pHi 180) cInv1mx2Lo)
          else
            mulLo (getP x1pLo (k1Inf (r : ℤ))) (mulLo (getP x2pLo 155 - getP x2pHi 251) cInv1mx2Lo)) +
          mulLo (getP x1pLo (k1Inf ((r : ℤ) - 144))) (mulLo (getP x2pLo 109 - getP x2pHi 251) cInv1mx2Lo) : ℕ) : ℝ) / (SC : ℝ) ≤
        (∑ q ∈ Finset.Icc (-154 : ℤ) 154,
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
        x1 ^ k1Inf ((r : ℤ) - 144) * ((x2 ^ 109 - x2 ^ 251) / (1 - x2)) := by
      intro res hres
      have hq3 : ((mulLo (getP x1pLo (k1Inf ((r : ℤ) - 144))) res.1 +
          mulLo (getP x1pLo (k1Inf ((r : ℤ) - 72))) res.2.1 +
          mulLo (getP x1pLo (k1Inf (r : ℤ))) res.2.2.1 +
          mulLo (getP x1pLo (k1Inf ((r : ℤ) + 72))) res.2.2.2 : ℕ) : ℝ) / (SC : ℝ) ≤
          ∑ q ∈ Finset.Icc (-154 : ℤ) 154,
            x1 ^ k1Inf ((r : ℤ) + 72 * bestD1K r q) * x2 ^ k1Inf (q - 71 * bestD1K r q) := by
        have t1 := hq3_mul ((r : ℤ) - 144) res.1 (by omega)
        have t2 := hq3_mul ((r : ℤ) - 72) res.2.1 (by omega)
        have t3 := hq3_mul (r : ℤ) res.2.2.1 (by omega)
        have t4 := hq3_mul ((r : ℤ) + 72) res.2.2.2 (by omega)
        simp only [Nat.cast_add, add_div]
        exact (add_le_add (add_le_add (add_le_add t1 t2) t3) t4).trans hres
      rw [Nat.cast_add, add_div, Nat.cast_add, add_div, Nat.cast_add, add_div, Nat.cast_add, add_div]
      exact add_le_add (add_le_add (add_le_add (add_le_add hq3 hq4) hq5) hq2) hq1
    unfold zd1OneR
    rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq,
        strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, let4s_eq]
    rw [ha0, ha1, ham1, ham2, cW1_eq, cW2_eq]
    exact haux _ hq3_base
  have hsum_step : ∀ (rem r acc : ℕ),
      zd1AllStep x1pLo x2pLo x2pHi cInv1mx2Lo rem r acc =
      acc + ∑ i ∈ Finset.Ico r (r + rem), zd1OneR x1pLo x2pLo x2pHi cInv1mx2Lo i := by
    intro rem
    induction rem with
    | zero => intro r acc; simp [zd1AllStep]
    | succ m ih =>
      intro r acc
      dsimp only [zd1AllStep]; rw [strictNat_eq, ih]
      have hIco : Finset.Ico r (r + (m + 1)) = insert r (Finset.Ico (r + 1) (r + 1 + m)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]; omega
  have hsum_eq : (zd1AllStep x1pLo x2pLo x2pHi cInv1mx2Lo 72 0 0 : ℝ) / (SC : ℝ) =
      ∑ r ∈ Finset.range 72, (zd1OneR x1pLo x2pLo x2pHi cInv1mx2Lo r : ℝ) / (SC : ℝ) := by
    rw [hsum_step 72 0 0, Nat.zero_add, show Finset.Ico 0 (0 + 72) = Finset.range 72 by ext x; simp]
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
  have h1 : (cZD1Lo : ℝ) / (SC : ℝ) ≤ (zd1AllStep x1pLo x2pLo x2pHi cInv1mx2Lo 72 0 0 : ℝ) / (SC : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hZD_nat) SC_pos.le
  refine h1.trans ((le_of_eq hsum_eq).trans ?_)
  rw [← range72_def]
  exact (Finset.sum_le_sum fun r hr => hrow_le r (mem_range72_iff.mp hr)).trans (ZD1_lower_bound βD_cert_pos)

private theorem ZD1_cert_lower_bound :
    (cZD1Lo : ℝ) / (SC : ℝ) ≤ ZD1 βD_cert := by
  have hck : checkZD1CertCore (buildPowLo cX1Lo 250) (buildPowLo cX2Lo 260) (buildPowHi cX2Hi 260) = true := by
    have h := checkZD1Cert_ok; dsimp only [checkZD1Cert] at h
    rw [strictNat_eq, strictNat_eq, strictNat_eq] at h; exact h
  exact ZD1_cert_lower_bound_aux _ _ _ hck
    (buildPowLo_sound (by decide +kernel : cX1Lo ≤ SC) x1_bounds.1 250)
    (buildPowLo_sound (by decide +kernel : cX2Lo ≤ SC) x2_bounds.1 260)
    (buildPowHi_sound (by decide +kernel : cX2Hi ≤ SC) (Real.exp_pos _).le x2_bounds.2 260)


private def checkStripsAndDotsCore (bA bB aA0 aB0 tA tB : ℕ) : Bool :=
  let pB := (bA, bB)
  let pA := (aB0, aA0)
  let p35 := (tA, tB)
  let3s (coarsenPair 4 pB) fun b4A b4B b4Ok =>
  let3s (coarsenPair 4 pA) fun a4A a4B a4Ok =>
  let3s (coarsenPair 4 p35) fun t4A t4B t4Ok =>
  let mB4 := (b4A, b4B)
  let mA4 := (a4A, a4B)
  let m35_4 := (t4A, t4B)
  let3s (convPair mB4 m35_4 432 592 483 541) fun l1A l1B l1Ok =>
  let3s (convPair m35_4 mA4 483 541 432 592) fun rA rB rOk =>
  let3s (convPair (l1A, l1B) m35_4 403 620 483 541) fun l2A l2B l2Ok =>
    b4Ok && a4Ok && t4Ok && l1Ok && rOk && l2Ok &&
    decide (dotGePair pB pA 1 ≤ cD2) &&
    decide (dotGePair (l1A, l1B) mA4 1 ≤ cD3) &&
    decide (dotGePair (l1A, l1B) (rA, rB) 2 ≤ cD4) &&
    decide (dotGePair (l2A, l2B) (rA, rB) 2 ≤ cD5)

private def checkStripsAndDots : Bool :=
  strictNat (packChunks StripB0.dataA + packChunks StripB1.dataA + packChunks StripB2.dataA + packChunks StripB3.dataA) fun bA =>
  strictNat (packChunks StripB0.dataB + packChunks StripB1.dataB + packChunks StripB2.dataB + packChunks StripB3.dataB) fun bB =>
  strictNat (packChunks StripA0.dataA + packChunks StripA1.dataA + packChunks StripA2.dataA + packChunks StripA3.dataA) fun aA0 =>
  strictNat (packChunks StripA0.dataB + packChunks StripA1.dataB + packChunks StripA2.dataB + packChunks StripA3.dataB) fun aB0 =>
  strictNat (packChunks StripT0.dataA + packChunks StripT1.dataA + packChunks StripT2.dataA) fun tA =>
  strictNat (packChunks StripT0.dataB + packChunks StripT1.dataB + packChunks StripT2.dataB) fun tB =>
    checkStripsAndDotsCore bA bB aA0 aB0 tA tB

private theorem checkStripsAndDots_ok : checkStripsAndDots = true := by decide +kernel

private theorem pairMinSum_cert_bounds_aux (bA bB aA0 aB0 tA tB : ℕ) {bkB bkA0 bk35 : ℤ → ℤ}
    (hck : checkStripsAndDotsCore bA bB aA0 aB0 tA tB = true)
    (hVB : ValidShiftBucket βD_cert (paramB : ℤ) bkB (bA, bB))
    (hVA0 : ValidShiftBucket βD_cert (paramA : ℤ) bkA0 (aA0, aB0))
    (hV35 : ValidShiftBucket βD_cert 35 bk35 (tA, tB)) :
    pairMinSum βD_cert (shiftV2 2) ≤ ((cFD2 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 2 ∧
    pairMinSum βD_cert (shiftV2 3) ≤ ((cFD3 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 3 ∧
    pairMinSum βD_cert (shiftV2 4) ≤ ((cFD4 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 4 ∧
    pairMinSum βD_cert (shiftV2 5) ≤ ((cFD5 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 5 := by
  dsimp only [checkStripsAndDotsCore] at hck
  rw [let3s_eq, let3s_eq, let3s_eq, let3s_eq, let3s_eq, let3s_eq] at hck
  set pB := (bA, bB)
  set pA := (aB0, aA0)
  set p35 := (tA, tB)
  rcases hmB4 : coarsenPair 4 pB with ⟨b4A, b4B, b4Ok⟩
  rcases hmA4 : coarsenPair 4 pA with ⟨a4A, a4B, a4Ok⟩
  rcases hm35_4 : coarsenPair 4 p35 with ⟨t4A, t4B, t4Ok⟩
  rw [hmB4, hmA4, hm35_4] at hck; dsimp only at hck
  set mB4 := (b4A, b4B)
  set mA4 := (a4A, a4B)
  set m35_4 := (t4A, t4B)
  rcases hqL1 : convPair mB4 m35_4 432 592 483 541 with ⟨l1A, l1B, l1Ok⟩
  rcases hqR : convPair m35_4 mA4 483 541 432 592 with ⟨rA, rB, rOk⟩
  rcases hqL2 : convPair (l1A, l1B) m35_4 403 620 483 541 with ⟨l2A, l2B, l2Ok⟩
  rw [hqL1, hqR, hqL2] at hck; dsimp only at hck
  rcases Bool.and_eq_true_iff.mp hck with ⟨h1c, hd5⟩
  rcases Bool.and_eq_true_iff.mp h1c with ⟨h1b, hd4⟩
  rcases Bool.and_eq_true_iff.mp h1b with ⟨h1a, hd3⟩
  rcases Bool.and_eq_true_iff.mp h1a with ⟨h19, hd2⟩
  rcases Bool.and_eq_true_iff.mp h19 with ⟨h18, hl2Ok⟩
  rcases Bool.and_eq_true_iff.mp h18 with ⟨h17, hrOk⟩
  rcases Bool.and_eq_true_iff.mp h17 with ⟨h16, hl1Ok⟩
  rcases Bool.and_eq_true_iff.mp h16 with ⟨h15, ht4Ok⟩
  rcases Bool.and_eq_true_iff.mp h15 with ⟨hb4Ok, ha4Ok⟩
  rw [decide_eq_true_eq] at hd2 hd3 hd4 hd5
  have hVA := validShiftBucket_neg_of_pos hVA0
  have hVB4 := validShiftBucket_coarsen (by omega : 1 ≤ 4) hVB (by rw [hmB4]; exact hb4Ok)
  dsimp only at hVB4; rw [hmB4] at hVB4; dsimp only at hVB4
  have hVA4 := validShiftBucket_coarsen (by omega : 1 ≤ 4) hVA (by rw [hmA4]; exact ha4Ok)
  dsimp only at hVA4; rw [hmA4] at hVA4; dsimp only at hVA4
  have hV35_4 := validShiftBucket_coarsen (by omega : 1 ≤ 4) hV35 (by rw [hm35_4]; exact ht4Ok)
  dsimp only at hV35_4; rw [hm35_4] at hV35_4; dsimp only at hV35_4
  have hp2 : pairMinSum βD_cert (shiftV2 2) ≤ (cD2 : ℝ) / (SC : ℝ) :=
    (pairMinSum_shiftV2_2 hVB hVA 1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hd2) SC_pos.le)
  have hp3 : pairMinSum βD_cert (shiftV2 3) ≤ (cD3 : ℝ) / (SC : ℝ) := by
    have h := pairMinSum_shiftV2_3 hVB4 hV35_4 hVA4 432 592 483 541 (by rw [hqL1]; exact hl1Ok) 1
    dsimp only at h; rw [hqL1] at h; dsimp only at h
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hd3) SC_pos.le)
  have hp4 : pairMinSum βD_cert (shiftV2 4) ≤ (cD4 : ℝ) / (SC : ℝ) := by
    have h := pairMinSum_shiftV2_4 hVB4 hV35_4 hVA4 432 592 483 541 432 592
      (by rw [hqL1]; exact hl1Ok) (by rw [hqR]; exact hrOk) 2
    dsimp only at h; rw [hqL1, hqR] at h; dsimp only at h
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hd4) SC_pos.le)
  have hp5 : pairMinSum βD_cert (shiftV2 5) ≤ (cD5 : ℝ) / (SC : ℝ) := by
    have h := pairMinSum_shiftV2_5 hVB4 hV35_4 hVA4 432 592 483 541 432 592 403 620
      (by rw [hqL1]; exact hl1Ok) (by rw [hqR]; exact hrOk)
      (by dsimp only; rw [hqL1]; dsimp only; rw [hqL2]; exact hl2Ok) 2
    dsimp only at h; rw [hqL1, hqR] at h; dsimp only at h; rw [hqL2] at h; dsimp only at h
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hd5) SC_pos.le)
  have hdiv_pow : ∀ (k dN fN : ℕ), dN * SC ^ k ≤ fN * cZD1Lo ^ k →
      pairMinSum βD_cert (shiftV2 k) ≤ (dN : ℝ) / (SC : ℝ) →
      pairMinSum βD_cert (shiftV2 k) ≤ ((fN : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ k := by
    intro k dN fN hnat hle
    refine hle.trans ?_
    have hpow : ((cZD1Lo : ℝ) / (SC : ℝ)) ^ k ≤ (ZD1 βD_cert) ^ k :=
      pow_le_pow_left₀ (by positivity) ZD1_cert_lower_bound k
    have hr : (dN : ℝ) * (SC : ℝ) ^ k ≤ (fN : ℝ) * (cZD1Lo : ℝ) ^ k := by exact_mod_cast hnat
    have hstep : (dN : ℝ) / (SC : ℝ) ≤ ((fN : ℝ) / (SC : ℝ)) * ((cZD1Lo : ℝ) / (SC : ℝ)) ^ k := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ SC_pos (mul_pos SC_pos (pow_pos SC_pos k))]
      nlinarith only [hr, SC_pos]
    exact hstep.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  refine ⟨hdiv_pow 2 cD2 cFD2 (by decide +kernel) hp2,
          hdiv_pow 3 cD3 cFD3 (by decide +kernel) hp3,
          hdiv_pow 4 cD4 cFD4 (by decide +kernel) hp4,
          hdiv_pow 5 cD5 cFD5 (by decide +kernel) hp5⟩

private theorem pairMinSum_cert_bounds :
    pairMinSum βD_cert (shiftV2 2) ≤ ((cFD2 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 2 ∧
    pairMinSum βD_cert (shiftV2 3) ≤ ((cFD3 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 3 ∧
    pairMinSum βD_cert (shiftV2 4) ≤ ((cFD4 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 4 ∧
    pairMinSum βD_cert (shiftV2 5) ≤ ((cFD5 : ℝ) / (SC : ℝ)) * (ZD1 βD_cert) ^ 5 := by
  have hck : checkStripsAndDotsCore
      (packChunks StripB0.dataA + packChunks StripB1.dataA + packChunks StripB2.dataA + packChunks StripB3.dataA)
      (packChunks StripB0.dataB + packChunks StripB1.dataB + packChunks StripB2.dataB + packChunks StripB3.dataB)
      (packChunks StripA0.dataA + packChunks StripA1.dataA + packChunks StripA2.dataA + packChunks StripA3.dataA)
      (packChunks StripA0.dataB + packChunks StripA1.dataB + packChunks StripA2.dataB + packChunks StripA3.dataB)
      (packChunks StripT0.dataA + packChunks StripT1.dataA + packChunks StripT2.dataA)
      (packChunks StripT0.dataB + packChunks StripT1.dataB + packChunks StripT2.dataB) = true := by
    have h := checkStripsAndDots_ok; dsimp only [checkStripsAndDots] at h
    rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq] at h; exact h
  have hx1p : ∀ k ≤ 220, Real.exp (-βD_cert * (paramW1 : ℝ)) ^ k ≤ (getP (buildPowHi cX1Hi 220) k : ℝ) / (SC : ℝ) :=
    buildPowHi_sound (by decide +kernel : cX1Hi ≤ SC) (Real.exp_pos _).le x1_bounds.2 220
  have hx2p : ∀ k ≤ 600, Real.exp (-βD_cert * (paramW2 : ℝ)) ^ k ≤ (getP (buildPowHi cX2Hi 600) k : ℝ) / (SC : ℝ) :=
    buildPowHi_sound (by decide +kernel : cX2Hi ≤ SC) (Real.exp_pos _).le x2_bounds.2 600
  have h1mx2_ge : ((SC - cX2Hi : ℕ) : ℝ) / (SC : ℝ) ≤ 1 - Real.exp (-βD_cert * (paramW2 : ℝ)) := by
    have hle : cX2Hi ≤ SC := by decide +kernel
    rw [Nat.cast_sub hle, sub_div, div_self SC_pos.ne']; linarith only [x2_bounds.2]
  have hSCmX2_pos : 0 < SC - cX2Hi := by decide +kernel
  have h1mx2_pos : 0 < 1 - Real.exp (-βD_cert * (paramW2 : ℝ)) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hSCmX2_pos) SC_pos) h1mx2_ge
  have hinv : 1 / (1 - Real.exp (-βD_cert * (paramW2 : ℝ))) ≤ (cInv1mx2Hi : ℝ) / (SC : ℝ) := by
    have h1 : 1 / (1 - Real.exp (-βD_cert * (paramW2 : ℝ))) ≤ (SC : ℝ) / ((SC - cX2Hi : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ h1mx2_pos (by exact_mod_cast hSCmX2_pos)]
      have hmul := (div_le_iff₀ SC_pos).mp h1mx2_ge; linarith only [hmul]
    exact h1.trans (le_divHi SC hSCmX2_pos)
  have hbw_pos : 0 < cBW_nat := by decide +kernel
  have hVB := validShiftBucket_mk (buildStripFrom4Chunks_sound βD_cert_pos hx1p hx2p hinv 0 (by omega) 197 (paramB : ℤ)
      (by rw [paramA1_def, paramB1_def, paramB_def]; norm_num) 423 155
      (by omega) (by omega) (by omega) (by omega) cBW_nat hbw_pos false
      (by decide +kernel) StripB0.cert_ok StripB1.cert_ok StripB2.cert_ok StripB3.cert_ok)
  have hVA0 := validShiftBucket_mk (buildStripFrom4Chunks_sound βD_cert_pos hx1p hx2p hinv 35 (by omega) 162 (paramA : ℤ)
      (by rw [paramA1_def, paramB1_def, paramA_def]; norm_num) 388 155
      (by omega) (by omega) (by omega) (by omega) cBW_nat hbw_pos true
      (by decide +kernel) StripA0.cert_ok StripA1.cert_ok StripA2.cert_ok StripA3.cert_ok)
  have hV35 := validShiftBucket_mk (buildStripFrom3Chunks_sound βD_cert_pos hx1p hx2p hinv 37 (by omega) (-36) 35
      (by rw [paramA1_def, paramB1_def]; norm_num) 190 191
      (by omega) (by omega) (by omega) (by omega) cBW_nat hbw_pos false
      (by decide +kernel) StripT0.cert_ok StripT1.cert_ok StripT2.cert_ok)
  exact pairMinSum_cert_bounds_aux _ _ _ _ _ _ hck hVB hVA0 hV35


private def gapSubLoop (sqLo sqHi : ℕ) (d a0 : ℤ) (skipCenter : Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let prev := gapSubLoop sqLo sqHi d a0 skipCenter n
    let a : ℤ := a0 + (n : ℤ)
    if -(cU : ℤ) ≤ a ∧ a ≤ (cU : ℤ) ∧ (!skipCenter ∨ a < -11 ∨ 11 < a) then
      let ka := a.natAbs + (a + d).natAbs
      let kt := k1Inf a + k1Inf (a + d)
      if ka < kt ∧ ka ≤ 550 ∧ kt ≤ 550 then
        let lo := getP sqLo ka
        let hi := getP sqHi kt
        if hi ≤ lo then prev + (lo - hi) else prev
      else prev
    else prev

private def f1DHi (cHi : ℕ) (sqLo sqHi : ℕ) (d : ℤ) : ℕ :=
  let ad := d.natAbs
  let base := mulHi (ad * SC + cHi) (getP sqHi ad)
  let sub1 := gapSubLoop sqLo sqHi d (-11) false 23
  let sub2 := gapSubLoop sqLo sqHi d (-d - 11) true 23
  base - (sub1 + sub2)

private def f1_2DLoop (c1Hi c2Hi : ℕ) (sq1Lo sq1Hi sq2Lo sq2Hi : ℕ) (r : ℕ) (q : ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let prev := f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q n
    let m : ℤ := -7 + (n : ℤ)
    let d1 : ℤ := (r : ℤ) + 72 * m
    let d2 : ℤ := q - 71 * m
    if d1.natAbs ≤ 500 ∧ d2.natAbs ≤ 500 then
      prev + mulHi (f1DHi c1Hi sq1Lo sq1Hi d1) (f1DHi c2Hi sq2Lo sq2Hi d2)
    else prev

private def f1_2DHi (c1Hi c2Hi : ℕ) (sq1Lo sq1Hi sq2Lo sq2Hi : ℕ) (s : ℤ) : ℕ :=
  let r : ℕ := ((-s) % 72).toNat
  let q : ℤ := (s - 71 * (r : ℤ)) / 72
  divHi (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q 14) cZD1Lo

private theorem gapSubLoop_sound {sq : ℝ} {sqLo sqHi : ℕ}
    (hsq_pos : 0 < sq) (hsq_lt1 : sq < 1)
    (hLo : ∀ k ≤ 550, (getP sqLo k : ℝ) / (SC : ℝ) ≤ sq ^ k)
    (hHi : ∀ k ≤ 550, sq ^ k ≤ (getP sqHi k : ℝ) / (SC : ℝ))
    (d a0 : ℤ) (skipCenter : Bool) (n : ℕ) :
    (gapSubLoop sqLo sqHi d a0 skipCenter n : ℝ) / (SC : ℝ) ≤
      ∑ a ∈ (Finset.Ico a0 (a0 + (n : ℤ))).filter (fun a =>
          -(paramU : ℤ) ≤ a ∧ a ≤ (paramU : ℤ) ∧ (!skipCenter ∨ a < -11 ∨ 11 < a)),
        (sq ^ (a.natAbs + (a + d).natAbs) - sq ^ (k1Inf a + k1Inf (a + d))) := by
  induction n with
  | zero => simp [gapSubLoop]
  | succ m ih =>
    have hIco : Finset.Ico a0 (a0 + ((m + 1 : ℕ) : ℤ)) = insert (a0 + (m : ℤ)) (Finset.Ico a0 (a0 + (m : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    have hnot : a0 + (m : ℤ) ∉ Finset.Ico a0 (a0 + (m : ℤ)) := by simp
    rw [hIco, Finset.filter_insert]
    dsimp only [gapSubLoop]
    rw [cU_eq]
    set a : ℤ := a0 + (m : ℤ)
    by_cases hmem : -(paramU : ℤ) ≤ a ∧ a ≤ (paramU : ℤ) ∧ (!skipCenter ∨ a < -11 ∨ 11 < a)
    · rw [ite_eq_left hmem, ite_eq_left hmem]
      rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
      have hterm_nn : 0 ≤ sq ^ (a.natAbs + (a + d).natAbs) - sq ^ (k1Inf a + k1Inf (a + d)) := by
        have hle : a.natAbs + (a + d).natAbs ≤ k1Inf a + k1Inf (a + d) :=
          Nat.add_le_add (k1Inf_ge_natAbs a) (k1Inf_ge_natAbs (a + d))
        have hpow := pow_le_pow_of_le_one hsq_pos.le hsq_lt1.le hle
        linarith only [hpow]
      split_ifs with h1 h2
      · rw [Nat.cast_add, add_div, Nat.cast_sub h2, sub_div]
        have hlo := hLo (a.natAbs + (a + d).natAbs) h1.2.1
        have hhi := hHi (k1Inf a + k1Inf (a + d)) h1.2.2
        linarith only [ih, hlo, hhi]
      · linarith only [ih, hterm_nn]
      · linarith only [ih, hterm_nn]
    · rw [ite_eq_right hmem, ite_eq_right hmem]; exact ih

private theorem f1_2DHi_sound {c1Hi c2Hi : ℕ} {sq1Lo sq1Hi sq2Lo sq2Hi : ℕ}
    (hc1 : (1 + Real.exp (-βD_cert * (paramW1 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW1 : ℝ))) ≤ (c1Hi : ℝ) / (SC : ℝ))
    (hc2 : (1 + Real.exp (-βD_cert * (paramW2 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW2 : ℝ))) ≤ (c2Hi : ℝ) / (SC : ℝ))
    (h1Lo : ∀ k ≤ 550, (getP sq1Lo k : ℝ) / (SC : ℝ) ≤ Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) ^ k)
    (h1Hi : ∀ k ≤ 550, Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) ^ k ≤ (getP sq1Hi k : ℝ) / (SC : ℝ))
    (h2Lo : ∀ k ≤ 550, (getP sq2Lo k : ℝ) / (SC : ℝ) ≤ Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ^ k)
    (h2Hi : ∀ k ≤ 550, Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ^ k ≤ (getP sq2Hi k : ℝ) / (SC : ℝ))
    (s : ℤ) :
    F1 βD_cert s ≤ ((f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi s : ℝ) / (SC : ℝ)) * ZD1 βD_cert := by
  let sq1 := Real.exp (-(βD_cert / 2) * (paramW1 : ℝ))
  let sq2 := Real.exp (-(βD_cert / 2) * (paramW2 : ℝ))
  have hsq1_pos : 0 < sq1 := Real.exp_pos _
  have hsq2_pos : 0 < sq2 := Real.exp_pos _
  have hsq1_lt1 : sq1 < 1 := by
    dsimp only [sq1]; rw [Real.exp_lt_one_iff]
    have hw1 : (0 : ℝ) < (paramW1 : ℝ) := by rw [paramW1_def]; positivity
    nlinarith only [βD_cert_pos, hw1]
  have hsq2_lt1 : sq2 < 1 := by
    dsimp only [sq2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith only [βD_cert_pos, hw2]
  have hsq1_sq : sq1 ^ 2 = Real.exp (-βD_cert * (paramW1 : ℝ)) := by
    dsimp only [sq1]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2_sq : sq2 ^ 2 = Real.exp (-βD_cert * (paramW2 : ℝ)) := by
    dsimp only [sq2]; rw [sq, ← Real.exp_add]; congr 1; ring
  let P1 : Finset ℤ := (Finset.Ico (-11 : ℤ) (-11 + (23 : ℕ))).filter
    (fun a => -(paramU : ℤ) ≤ a ∧ a ≤ (paramU : ℤ) ∧ (!false ∨ a < -11 ∨ 11 < a))
  let P2 : ℤ → Finset ℤ := fun d => (Finset.Ico (-d - 11) (-d - 11 + (23 : ℕ))).filter
    (fun a => -(paramU : ℤ) ≤ a ∧ a ≤ (paramU : ℤ) ∧ (!true ∨ a < -11 ∨ 11 < a))
  let pts : ℤ → Finset ℤ := fun d => P1 ∪ P2 d
  have hpts_sub : ∀ d, pts d ⊆ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ) := fun d a ha => by
    rcases Finset.mem_union.mp ha with h1 | h2
    · rcases (Finset.mem_filter.mp h1).2 with ⟨h1a, h1b, _⟩; exact Finset.mem_Icc.mpr ⟨h1a, h1b⟩
    · rcases (Finset.mem_filter.mp h2).2 with ⟨h2a, h2b, _⟩; exact Finset.mem_Icc.mpr ⟨h2a, h2b⟩
  have hpts_disj : ∀ d, Disjoint P1 (P2 d) := fun d => by
    rw [Finset.disjoint_left]; intro a h1 h2
    have hm1 := Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1
    have hm2 := (Finset.mem_filter.mp h2).2.2.2
    simp only [Bool.not_true, Bool.false_eq_true, false_or] at hm2
    push_cast at hm1; omega
  have hf1D_le : ∀ {sq : ℝ} {cHi : ℕ} {sqLo sqHi : ℕ} (d : ℤ),
      0 < sq → sq < 1 →
      (1 + sq ^ 2) / (1 - sq ^ 2) ≤ (cHi : ℝ) / (SC : ℝ) →
      (∀ k ≤ 550, (getP sqLo k : ℝ) / (SC : ℝ) ≤ sq ^ k) →
      (∀ k ≤ 550, sq ^ k ≤ (getP sqHi k : ℝ) / (SC : ℝ)) →
      d.natAbs ≤ 500 →
      ((d.natAbs : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2)) * sq ^ d.natAbs -
        ∑ a ∈ pts d, (sq ^ (a.natAbs + (a + d).natAbs) - sq ^ (k1Inf a + k1Inf (a + d))) ≤
      (f1DHi cHi sqLo sqHi d : ℝ) / (SC : ℝ) := by
    intro sq cHi sqLo sqHi d hsp hsl hch hlo hhi hd
    have hbase : ((d.natAbs : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2)) * sq ^ d.natAbs ≤
        (mulHi (d.natAbs * SC + cHi) (getP sqHi d.natAbs) : ℝ) / (SC : ℝ) := by
      have h1 : (d.natAbs : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2) ≤ ((d.natAbs * SC + cHi : ℕ) : ℝ) / (SC : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, add_div ((d.natAbs : ℝ) * (SC : ℝ)) (cHi : ℝ) (SC : ℝ),
            mul_div_cancel_right₀ _ SC_pos.ne']
        linarith only [hch]
      have h2 := hhi d.natAbs (by omega)
      exact (mul_le_mul h1 h2 (pow_nonneg hsp.le _) (by positivity)).trans (le_mulHi _ _)
    have hsub1 := gapSubLoop_sound hsp hsl hlo hhi d (-11) false 23
    have hsub2 := gapSubLoop_sound hsp hsl hlo hhi d (-d - 11) true 23
    rw [Finset.sum_union (hpts_disj d)]
    dsimp only [f1DHi]
    by_cases hge : gapSubLoop sqLo sqHi d (-11) false 23 + gapSubLoop sqLo sqHi d (-d - 11) true 23 ≤
        mulHi (d.natAbs * SC + cHi) (getP sqHi d.natAbs)
    · rw [Nat.cast_sub hge, sub_div, Nat.cast_add, add_div (gapSubLoop sqLo sqHi d (-11) false 23 : ℝ)]
      dsimp only [P1, P2]
      linarith only [hbase, hsub1, hsub2]
    · have hz : mulHi (d.natAbs * SC + cHi) (getP sqHi d.natAbs) -
          (gapSubLoop sqLo sqHi d (-11) false 23 + gapSubLoop sqLo sqHi d (-d - 11) true 23) = 0 := by omega
      rw [hz, Nat.cast_zero, zero_div]
      have hge' : mulHi (d.natAbs * SC + cHi) (getP sqHi d.natAbs) ≤
          gapSubLoop sqLo sqHi d (-11) false 23 + gapSubLoop sqLo sqHi d (-d - 11) true 23 :=
        Nat.le_of_not_ge hge
      have hlt_r : (mulHi (d.natAbs * SC + cHi) (getP sqHi d.natAbs) : ℝ) / (SC : ℝ) ≤
          (gapSubLoop sqLo sqHi d (-11) false 23 : ℝ) / (SC : ℝ) +
          (gapSubLoop sqLo sqHi d (-d - 11) true 23 : ℝ) / (SC : ℝ) := by
        rw [← add_div, ← Nat.cast_add]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hge') SC_pos.le
      dsimp only [P1, P2]
      linarith only [hbase, hsub1, hsub2, hlt_r]
  have h2D := F1_le_2D_factorized βD_cert_pos s pts pts hpts_sub hpts_sub
  set r : ℕ := ((-s) % 72).toNat
  set q : ℤ := (s - 71 * (r : ℤ)) / 72
  have hloop_le : ∀ (n : ℕ), n ≤ 14 →
      ∑ m ∈ (Finset.Ico (-7 : ℤ) (-7 + (n : ℤ))).filter (fun m =>
          ((r : ℤ) + 72 * m).natAbs ≤ 2 * paramU ∧ (q - 71 * m).natAbs ≤ 2 * paramU),
        (((((r : ℤ) + 72 * m).natAbs : ℝ) + (1 + sq1 ^ 2) / (1 - sq1 ^ 2)) * sq1 ^ ((r : ℤ) + 72 * m).natAbs -
          ∑ a ∈ pts ((r : ℤ) + 72 * m), (sq1 ^ (a.natAbs + (a + ((r : ℤ) + 72 * m)).natAbs) -
            sq1 ^ (k1Inf a + k1Inf (a + ((r : ℤ) + 72 * m))))) *
        ((((q - 71 * m).natAbs : ℝ) + (1 + sq2 ^ 2) / (1 - sq2 ^ 2)) * sq2 ^ (q - 71 * m).natAbs -
          ∑ a ∈ pts (q - 71 * m), (sq2 ^ (a.natAbs + (a + (q - 71 * m)).natAbs) -
            sq2 ^ (k1Inf a + k1Inf (a + (q - 71 * m))))) ≤
      (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q n : ℝ) / (SC : ℝ) := by
    intro n hn
    induction n with
    | zero => simp [f1_2DLoop]
    | succ k ih =>
      have hIco : Finset.Ico (-7 : ℤ) (-7 + ((k + 1 : ℕ) : ℤ)) =
          insert (-7 + (k : ℤ)) (Finset.Ico (-7 : ℤ) (-7 + (k : ℤ))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
      have hnot : (-7 + (k : ℤ)) ∉ Finset.Ico (-7 : ℤ) (-7 + (k : ℤ)) := by simp
      rw [hIco, Finset.filter_insert]
      dsimp only [f1_2DLoop]
      set m : ℤ := -7 + (k : ℤ)
      have h500 : 2 * paramU = 500 := by rw [paramU_def]
      rw [h500] at ih ⊢
      by_cases hm : ((r : ℤ) + 72 * m).natAbs ≤ 500 ∧ (q - 71 * m).natAbs ≤ 500
      · rw [ite_eq_left hm, ite_eq_left hm]
        rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1), Nat.cast_add,
            add_div (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q k : ℝ)]
        have hf1 := hf1D_le ((r : ℤ) + 72 * m) hsq1_pos hsq1_lt1 (by rwa [hsq1_sq]) h1Lo h1Hi hm.1
        have hf2 := hf1D_le (q - 71 * m) hsq2_pos hsq2_lt1 (by rwa [hsq2_sq]) h2Lo h2Hi hm.2
        have hge0_2 : 0 ≤ (((q - 71 * m).natAbs : ℝ) + (1 + sq2 ^ 2) / (1 - sq2 ^ 2)) * sq2 ^ (q - 71 * m).natAbs -
            ∑ a ∈ pts (q - 71 * m), (sq2 ^ (a.natAbs + (a + (q - 71 * m)).natAbs) -
              sq2 ^ (k1Inf a + k1Inf (a + (q - 71 * m)))) :=
          (Finset.sum_nonneg fun _ _ => pow_nonneg hsq2_pos.le _).trans
            (sum_1D_k1Inf_le hsq2_pos hsq2_lt1 (q - 71 * m) paramU (pts (q - 71 * m)) (hpts_sub _))
        have hprod := (mul_le_mul hf1 hf2 hge0_2 (by positivity)).trans (le_mulHi _ _)
        linarith only [ih (by omega), hprod]
      · rw [ite_eq_right hm, ite_eq_right hm]; exact ih (by omega)
  have hIco14 : Finset.Ico (-7 : ℤ) (-7 + (14 : ℕ)) = Finset.Icc (-7 : ℤ) 6 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hF1_num : F1 βD_cert s ≤ (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q 14 : ℝ) / (SC : ℝ) := by
    have h14 := hloop_le 14 le_rfl
    rw [hIco14] at h14
    exact h2D.trans h14
  dsimp only [f1_2DHi]
  have hcZD_pos : 0 < cZD1Lo := by decide +kernel
  have hstep : (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q 14 : ℝ) / (SC : ℝ) ≤
      ((divHi (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q 14) cZD1Lo : ℝ) / (SC : ℝ)) *
      ((cZD1Lo : ℝ) / (SC : ℝ)) := by
    have h1 := le_divHi (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q 14) hcZD_pos
    have h2 : (f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q 14 : ℝ) / (SC : ℝ) =
        ((f1_2DLoop c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi r q 14 : ℝ) / (cZD1Lo : ℝ)) * ((cZD1Lo : ℝ) / (SC : ℝ)) := by
      have hcZD_ne : (cZD1Lo : ℝ) ≠ 0 := by exact_mod_cast hcZD_pos.ne'
      field_simp [hcZD_ne]
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact hF1_num.trans (hstep.trans (mul_le_mul_of_nonneg_left ZD1_cert_lower_bound (by positivity)))


private def cleanC0Hi (exp10366 s0 : ℕ) : ℕ :=
  let t1 := divHi ((s0 + 5112) * (s0 + 1420) * (s0 + 1420)) (5112 * 142 * 142)
  let t2 := divHi (164 * (s0 + 71 * 82)) 71
  let t3 := 14 * 510 * 510 * exp10366
  divHi (t1 + t2 + t3) cZD1Lo

private theorem clean_envelope_cert (s0 : ℕ) (hs0_ge : 8514 ≤ s0) {sq2pHi : ℕ}
    (hsq2Hi : ∀ k ≤ 550, Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ^ k ≤ (getP sq2pHi k : ℝ) / (SC : ℝ))
    (hs0_div : s0 / 72 ≤ 550) {rhoN : ℕ}
    (hrho_ok : mulHi (cleanC0Hi (getP sq2pHi 143) s0) (getP sq2pHi (s0 / 72)) ≤ rhoN) :
    ∀ (k : ℕ) (s : ℤ), 1 ≤ k → (s0 : ℤ) * (k : ℤ) ≤ (s.natAbs : ℤ) →
      F1 βD_cert s ≤ ((rhoN : ℝ) / (SC : ℝ)) ^ k * ZD1 βD_cert := by
  intro k s hk hs_ge
  have hc1_10 : (1 + Real.exp (-βD_cert * (paramW1 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW1 : ℝ))) ≤ 10 := by
    have h1 : Real.exp (-βD_cert * (paramW1 : ℝ)) ≤ 9 / 11 :=
      x1_bounds.2.trans (by dsimp only [cX1Hi]; rw [SC_def]; norm_num)
    have hpos : 0 < 1 - Real.exp (-βD_cert * (paramW1 : ℝ)) := by linarith only [h1]
    rw [div_le_iff₀ hpos]; linarith only [h1]
  have hc2_10 : (1 + Real.exp (-βD_cert * (paramW2 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW2 : ℝ))) ≤ 10 := by
    have h1 : Real.exp (-βD_cert * (paramW2 : ℝ)) ≤ 9 / 11 :=
      x2_bounds.2.trans (by dsimp only [cX2Hi]; rw [SC_def]; norm_num)
    have hpos : 0 < 1 - Real.exp (-βD_cert * (paramW2 : ℝ)) := by linarith only [h1]
    rw [div_le_iff₀ hpos]; linarith only [h1]
  have hs5112 : 5112 ≤ s.natAbs := by
    have : 8514 * 1 ≤ s0 * k := Nat.mul_le_mul hs0_ge hk
    omega
  have hclean := F1_clean_analytic_ub βD_cert_pos hc1_10 hc2_10 hs5112
  let βex : ℝ := βD_cert * (paramW2 : ℝ) / 144
  have hβex_pos : 0 < βex := by
    dsimp only [βex]; have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    exact div_pos (mul_pos βD_cert_pos hw2) (by norm_num)
  have hexp_sq2 : ∀ n : ℕ, Real.exp (-βex * (n : ℝ)) ≤ Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ^ (n / 72) := by
    intro n
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmul : ((n / 72 : ℕ) : ℝ) * 72 ≤ (n : ℝ) := by
      have : (n / 72) * 72 ≤ n := Nat.div_mul_le_self n 72
      exact_mod_cast this
    have : ((n / 72 : ℕ) : ℝ) * (-(βD_cert / 2) * (paramW2 : ℝ)) = -βex * (((n / 72 : ℕ) : ℝ) * 72) := by
      dsimp only [βex]; ring
    rw [this]; nlinarith only [hβex_pos, hmul]
  let Z0 : ℝ := (cZD1Lo : ℝ) / (SC : ℝ)
  have hZ0_pos : 0 < Z0 := by dsimp only [Z0, cZD1Lo]; rw [SC_def]; positivity
  let c3 : ℝ := 1 / (5112 * 142 ^ 2 * Z0)
  let c2 : ℝ := (20 / (5112 * 142) + 1 / 142 ^ 2) / Z0
  let c1 : ℝ := (100 / 5112 + 20 / 142 + 164 / 71) / Z0
  let c0 : ℝ := (100 + 164 * 82 + 14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) / Z0
  let C0 : ℝ := c3 * (s0 : ℝ) ^ 3 + c2 * (s0 : ℝ) ^ 2 + c1 * (s0 : ℝ) + c0
  have hpoly_eq : ∀ x : ℝ,
      (((x / 5112 + 1) * (x / 142 + 10) ^ 2 + 164 * (x / 71 + 82) +
        14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) / Z0) =
      c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := fun x => by
    dsimp only [c3, c2, c1, c0]; field_simp [hZ0_pos.ne']; ring
  have h3_le : 3 ≤ βex * (s0 : ℝ) := by
    have h1 : (8514 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_ge
    have hβ_ge : (1 : ℝ) / 1000 ≤ βex := by
      dsimp only [βex, βD_cert, R_cert, βS_cert]
      rw [paramRNum_def, paramRDen_def, paramW2_def]; norm_num
    nlinarith only [h1, hβ_ge]
  have hC0_ge1000 : 1000 ≤ C0 := by
    rw [show C0 = (((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 + 164 * ((s0 : ℝ) / 71 + 82) +
        14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) / Z0 from (hpoly_eq (s0 : ℝ)).symm]
    rw [le_div_iff₀ hZ0_pos]
    have h1 : (8514 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_ge
    have hZ0_le : Z0 ≤ 28 := by dsimp only [Z0, cZD1Lo]; rw [SC_def]; norm_num
    have hexp_nn : 0 ≤ Real.exp (-βex * 10366) := (Real.exp_pos _).le
    nlinarith only [h1, hZ0_le, hexp_nn]
  have hs_ge_r : (k : ℝ) * (s0 : ℝ) ≤ (s.natAbs : ℝ) := by
    have : ((s0 * k : ℕ) : ℝ) ≤ (s.natAbs : ℝ) := by exact_mod_cast (by omega : s0 * k ≤ s.natAbs)
    push_cast at this; linarith only [this]
  have henv := clean_envelope_pow_bound (βex := βex) (C0 := C0) (s0 := (s0 : ℝ)) (k := k) (s := (s.natAbs : ℝ))
    hβex_pos (by exact_mod_cast (by omega : 0 < s0)) h3_le hC0_ge1000 hk hs_ge_r
    (by dsimp only [c3]; positivity) (by dsimp only [c2]; positivity)
    (by dsimp only [c1]; positivity) (by dsimp only [c0]; positivity) rfl
  have hC0_ub : C0 ≤ (cleanC0Hi (getP sq2pHi 143) s0 : ℝ) / (SC : ℝ) := by
    rw [show C0 = (((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 + 164 * ((s0 : ℝ) / 71 + 82) +
        14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) / Z0 from (hpoly_eq (s0 : ℝ)).symm]
    have ht1 : ((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 ≤
        (divHi ((s0 + 5112) * (s0 + 1420) * (s0 + 1420)) (5112 * 142 * 142) : ℝ) / (SC : ℝ) := by
      have heq : ((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 =
          (((s0 + 5112) * (s0 + 1420) * (s0 + 1420) : ℕ) : ℝ) / ((5112 * 142 * 142 : ℕ) : ℝ) := by
        push_cast; ring
      rw [heq]; exact le_divHi _ (by omega)
    have ht2 : 164 * ((s0 : ℝ) / 71 + 82) ≤ (divHi (164 * (s0 + 71 * 82)) 71 : ℝ) / (SC : ℝ) := by
      have heq : 164 * ((s0 : ℝ) / 71 + 82) = ((164 * (s0 + 71 * 82) : ℕ) : ℝ) / (71 : ℕ) := by
        push_cast; ring
      rw [heq]; exact le_divHi _ (by omega)
    have ht3 : 14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366) ≤
        ((14 * 510 * 510 * getP sq2pHi 143 : ℕ) : ℝ) / (SC : ℝ) := by
      have h10366 : Real.exp (-βex * (10366 : ℕ)) ≤ (getP sq2pHi 143 : ℝ) / (SC : ℝ) :=
        (hexp_sq2 10366).trans (by simpa using hsq2Hi 143 (by omega))
      push_cast; rw [mul_div_assoc]; nlinarith only [h10366]
    have hnum_le : ((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 + 164 * ((s0 : ℝ) / 71 + 82) +
        14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366) ≤
        ((divHi ((s0 + 5112) * (s0 + 1420) * (s0 + 1420)) (5112 * 142 * 142) +
          divHi (164 * (s0 + 71 * 82)) 71 + 14 * 510 * 510 * getP sq2pHi 143 : ℕ) : ℝ) / (SC : ℝ) := by
      simp only [Nat.cast_add, add_div]; linarith only [ht1, ht2, ht3]
    dsimp only [cleanC0Hi, Z0]
    have hdiv_cancel : (((divHi ((s0 + 5112) * (s0 + 1420) * (s0 + 1420)) (5112 * 142 * 142) +
          divHi (164 * (s0 + 71 * 82)) 71 + 14 * 510 * 510 * getP sq2pHi 143 : ℕ) : ℝ) / (SC : ℝ)) /
        ((cZD1Lo : ℝ) / (SC : ℝ)) =
        ((divHi ((s0 + 5112) * (s0 + 1420) * (s0 + 1420)) (5112 * 142 * 142) +
          divHi (164 * (s0 + 71 * 82)) 71 + 14 * 510 * 510 * getP sq2pHi 143 : ℕ) : ℝ) / (cZD1Lo : ℝ) :=
      div_div_div_cancel_right₀ SC_pos.ne' _ _
    exact (div_le_div_of_nonneg_right hnum_le hZ0_pos.le).trans
      ((le_of_eq hdiv_cancel).trans (le_divHi _ (by decide +kernel : 0 < cZD1Lo)))
  have hbase_le : C0 * Real.exp (-βex * (s0 : ℝ)) ≤ (rhoN : ℝ) / (SC : ℝ) := by
    have he := (hexp_sq2 s0).trans (hsq2Hi (s0 / 72) hs0_div)
    have hprod := (mul_le_mul hC0_ub he (Real.exp_pos _).le (by positivity)).trans (le_mulHi _ _)
    exact hprod.trans (div_le_div_of_nonneg_right (by exact_mod_cast hrho_ok) SC_pos.le)
  have hpow : (C0 * Real.exp (-βex * (s0 : ℝ))) ^ k ≤ ((rhoN : ℝ) / (SC : ℝ)) ^ k :=
    pow_le_pow_left₀ (mul_nonneg (by linarith only [hC0_ge1000]) (Real.exp_pos _).le) hbase_le k
  have hZD_ge : Z0 ≤ ZD1 βD_cert := ZD1_cert_lower_bound
  have h1 : F1 βD_cert s ≤ (c3 * (s.natAbs : ℝ) ^ 3 + c2 * (s.natAbs : ℝ) ^ 2 + c1 * (s.natAbs : ℝ) + c0) *
      Real.exp (-βex * (s.natAbs : ℝ)) * Z0 := by
    rw [← hpoly_eq (s.natAbs : ℝ)]
    have hcancel : (((s.natAbs : ℝ) / 5112 + 1) * ((s.natAbs : ℝ) / 142 + 10) ^ 2 +
        164 * ((s.natAbs : ℝ) / 71 + 82) + 14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) / Z0 *
        Real.exp (-βex * (s.natAbs : ℝ)) * Z0 =
      (((s.natAbs : ℝ) / 5112 + 1) * ((s.natAbs : ℝ) / 142 + 10) ^ 2 +
        164 * ((s.natAbs : ℝ) / 71 + 82) + 14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) *
        Real.exp (-βex * (s.natAbs : ℝ)) := by field_simp [hZ0_pos.ne']
    rw [hcancel]; exact hclean
  exact h1.trans (mul_le_mul (henv.trans hpow) hZD_ge hZ0_pos.le (by positivity))


private def cADHi : ℕ := 114543367682387
private def cV2Tail : ℕ := 1355667387
private def cV4 : ℕ := 296358400
private def cVmid : ℕ := 200000
private def cVhi : ℕ := 1125030478

private def powHiNat (base : ℕ) : ℕ → ℕ
  | 0 => SC
  | n + 1 => mulHi (powHiNat base n) base

private theorem le_ceil_div_mul (a d : ℕ) (hd : 0 < d) : a ≤ ((a + d - 1) / d) * d := by
  have hm := Nat.div_add_mod (a + d - 1) d
  have hlt := Nat.mod_lt (a + d - 1) hd
  rw [mul_comm] at hm; omega

private theorem le_half_ceil_mul2 (a : ℕ) : a ≤ 2 * ((a + 1) / 2) := by omega

private theorem powHiNat_sound {base : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ (base : ℝ) / (SC : ℝ)) :
    ∀ n : ℕ, x ^ n ≤ (powHiNat base n : ℝ) / (SC : ℝ) := by
  intro n
  induction n with
  | zero => simp [powHiNat, div_self SC_pos.ne']
  | succ m ih =>
    dsimp only [powHiNat]; rw [pow_succ]
    exact (mul_le_mul ih hxb hx0 (by positivity)).trans (le_mulHi _ _)

private def checkMasterTailCertCore (sq1Lo sq1Hi sq2Lo sq2Hi : ℕ) : Bool :=
  let c1Hi := divHi (SC + cX1Hi) (SC - cX1Hi)
  let c2Hi := divHi (SC + cX2Hi) (SC - cX2Hi)
  let f35 := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 35
  let fB := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14184
  let fA := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14149
  let f14114 := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14114
  let f14219 := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14219
  let M4 := max (max f14114 fA) (max fB f14219)
  let v2t := divHi (mulHi (mulHi fB fA) (mulHi (mulHi f35 f35) (mulHi f35 f35))) (SC - f35)
  let M4_2 := mulHi M4 M4
  let M4_4 := mulHi M4_2 M4_2
  let v4 := (2080 * 2080 * M4_4 + 1) / 2
  let exp10366 := getP sq2Hi 143
  let rho28298 := mulHi (cleanC0Hi exp10366 28298) (getP sq2Hi (28298 / 72))
  let rhoMid := mulHi (cleanC0Hi exp10366 13834) (getP sq2Hi (13834 / 72))
  let rho22 := mulHi (cleanC0Hi exp10366 8514) (getP sq2Hi (8514 / 72))
  let r6p := powHiNat (6 * rho22) 22
  let num7 := 7 ^ 64
  let den5 := 2 * 5 ^ 64
  let vhi := (r6p * num7 + den5 - 1) / den5
  decide (f35 < SC) &&
  decide (v2t ≤ cV2Tail) &&
  decide (v4 ≤ cV4) &&
  decide (rho28298 ≤ mulLo M4 M4) &&
  decide (rhoMid * 100000 ≤ SC) &&
  decide (0 < rho22 ∧ rho22 * 6 ≤ SC) &&
  decide (vhi ≤ cVhi) &&
  decide (63 * cFD2 + 62 * cFD3 + 61 * cFD4 + 60 * cFD5 + 59 * cV2Tail + cV4 + cVmid + cVhi ≤ cADHi)

private def checkMasterTailCert : Bool :=
  strictNat (buildPowLo cSq1Lo 550) fun sq1Lo =>
  strictNat (buildPowHi cSq1Hi 550) fun sq1Hi =>
  strictNat (buildPowLo cSq2Lo 550) fun sq2Lo =>
  strictNat (buildPowHi cSq2Hi 550) fun sq2Hi =>
    checkMasterTailCertCore sq1Lo sq1Hi sq2Lo sq2Hi

private theorem checkMasterTailCert_ok : checkMasterTailCert = true := by decide +kernel

private theorem ZDiff_cert_lower_bound_aux (sq1Lo sq1Hi sq2Lo sq2Hi : ℕ)
    (hck : checkMasterTailCertCore sq1Lo sq1Hi sq2Lo sq2Hi = true)
    (h1Lo : ∀ k ≤ 550, (getP sq1Lo k : ℝ) / (SC : ℝ) ≤ Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) ^ k)
    (h1Hi : ∀ k ≤ 550, Real.exp (-(βD_cert / 2) * (paramW1 : ℝ)) ^ k ≤ (getP sq1Hi k : ℝ) / (SC : ℝ))
    (h2Lo : ∀ k ≤ 550, (getP sq2Lo k : ℝ) / (SC : ℝ) ≤ Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ^ k)
    (h2Hi : ∀ k ≤ 550, Real.exp (-(βD_cert / 2) * (paramW2 : ℝ)) ^ k ≤ (getP sq2Hi k : ℝ) / (SC : ℝ)) :
    ((cZD1Lo : ℝ) / (SC : ℝ)) ^ 64 * (1 - (cADHi : ℝ) / (SC : ℝ)) ≤ ZDiff c3eAlphabet βD_cert := by
  dsimp only [checkMasterTailCertCore] at hck
  set c1Hi := divHi (SC + cX1Hi) (SC - cX1Hi)
  set c2Hi := divHi (SC + cX2Hi) (SC - cX2Hi)
  set f35N := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 35
  set fBN := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14184
  set fAN := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14149
  set f14114N := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14114
  set f14219N := f1_2DHi c1Hi c2Hi sq1Lo sq1Hi sq2Lo sq2Hi 14219
  set M4N := max (max f14114N fAN) (max fBN f14219N)
  set rho28298N := mulHi (cleanC0Hi (getP sq2Hi 143) 28298) (getP sq2Hi (28298 / 72))
  set rhoMidN := mulHi (cleanC0Hi (getP sq2Hi 143) 13834) (getP sq2Hi (13834 / 72))
  set rho22N := mulHi (cleanC0Hi (getP sq2Hi 143) 8514) (getP sq2Hi (8514 / 72))
  rcases Bool.and_eq_true_iff.mp hck with ⟨h17, haD_nat⟩
  rcases Bool.and_eq_true_iff.mp h17 with ⟨h16, hvhi_nat⟩
  rcases Bool.and_eq_true_iff.mp h16 with ⟨h15, hrho22_nat⟩
  rcases Bool.and_eq_true_iff.mp h15 with ⟨h14, hrhoMid_nat⟩
  rcases Bool.and_eq_true_iff.mp h14 with ⟨h13, hrho28_nat⟩
  rcases Bool.and_eq_true_iff.mp h13 with ⟨h12, hv4_nat⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hf35_lt, hv2t_nat⟩
  rw [decide_eq_true_eq] at hf35_lt hv2t_nat hv4_nat hrho28_nat hrhoMid_nat hrho22_nat hvhi_nat haD_nat
  have hc1_le : (1 + Real.exp (-βD_cert * (paramW1 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW1 : ℝ))) ≤
      (c1Hi : ℝ) / (SC : ℝ) := by
    have hSCm1 : 0 < SC - cX1Hi := by decide +kernel
    have hle1 : cX1Hi ≤ SC := by decide +kernel
    have hden_ge : ((SC - cX1Hi : ℕ) : ℝ) / (SC : ℝ) ≤ 1 - Real.exp (-βD_cert * (paramW1 : ℝ)) := by
      rw [Nat.cast_sub hle1, sub_div, div_self SC_pos.ne']; linarith only [x1_bounds.2]
    have hnum_le : 1 + Real.exp (-βD_cert * (paramW1 : ℝ)) ≤ ((SC + cX1Hi : ℕ) : ℝ) / (SC : ℝ) := by
      rw [Nat.cast_add, add_div, div_self SC_pos.ne']; linarith only [x1_bounds.2]
    have h1 : (1 + Real.exp (-βD_cert * (paramW1 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW1 : ℝ))) ≤
        ((SC + cX1Hi : ℕ) : ℝ) / ((SC - cX1Hi : ℕ) : ℝ) := by
      have hden_pos : 0 < 1 - Real.exp (-βD_cert * (paramW1 : ℝ)) :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hSCm1) SC_pos) hden_ge
      rw [div_le_div_iff₀ hden_pos (by exact_mod_cast hSCm1)]
      have hm1 := mul_le_mul_of_nonneg_right hnum_le (Nat.cast_nonneg (SC - cX1Hi))
      have hm2 := mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg (SC + cX1Hi))
      have hrew : (((SC + cX1Hi : ℕ) : ℝ) / (SC : ℝ)) * ((SC - cX1Hi : ℕ) : ℝ) =
          ((SC + cX1Hi : ℕ) : ℝ) * (((SC - cX1Hi : ℕ) : ℝ) / (SC : ℝ)) := by ring
      linarith only [hm1, hm2, hrew]
    exact h1.trans (le_divHi _ hSCm1)
  have hc2_le : (1 + Real.exp (-βD_cert * (paramW2 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW2 : ℝ))) ≤
      (c2Hi : ℝ) / (SC : ℝ) := by
    have hSCm2 : 0 < SC - cX2Hi := by decide +kernel
    have hle2 : cX2Hi ≤ SC := by decide +kernel
    have hden_ge : ((SC - cX2Hi : ℕ) : ℝ) / (SC : ℝ) ≤ 1 - Real.exp (-βD_cert * (paramW2 : ℝ)) := by
      rw [Nat.cast_sub hle2, sub_div, div_self SC_pos.ne']; linarith only [x2_bounds.2]
    have hnum_le : 1 + Real.exp (-βD_cert * (paramW2 : ℝ)) ≤ ((SC + cX2Hi : ℕ) : ℝ) / (SC : ℝ) := by
      rw [Nat.cast_add, add_div, div_self SC_pos.ne']; linarith only [x2_bounds.2]
    have h1 : (1 + Real.exp (-βD_cert * (paramW2 : ℝ))) / (1 - Real.exp (-βD_cert * (paramW2 : ℝ))) ≤
        ((SC + cX2Hi : ℕ) : ℝ) / ((SC - cX2Hi : ℕ) : ℝ) := by
      have hden_pos : 0 < 1 - Real.exp (-βD_cert * (paramW2 : ℝ)) :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hSCm2) SC_pos) hden_ge
      rw [div_le_div_iff₀ hden_pos (by exact_mod_cast hSCm2)]
      have hm1 := mul_le_mul_of_nonneg_right hnum_le (Nat.cast_nonneg (SC - cX2Hi))
      have hm2 := mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg (SC + cX2Hi))
      have hrew : (((SC + cX2Hi : ℕ) : ℝ) / (SC : ℝ)) * ((SC - cX2Hi : ℕ) : ℝ) =
          ((SC + cX2Hi : ℕ) : ℝ) * (((SC - cX2Hi : ℕ) : ℝ) / (SC : ℝ)) := by ring
      linarith only [hm1, hm2, hrew]
    exact h1.trans (le_divHi _ hSCm2)
  have hf35 := f1_2DHi_sound hc1_le hc2_le h1Lo h1Hi h2Lo h2Hi 35
  have hfB : F1 βD_cert (paramB : ℤ) ≤ ((fBN : ℝ) / (SC : ℝ)) * ZD1 βD_cert := by
    rw [paramB_def]; exact f1_2DHi_sound hc1_le hc2_le h1Lo h1Hi h2Lo h2Hi 14184
  have hfA : F1 βD_cert (paramA : ℤ) ≤ ((fAN : ℝ) / (SC : ℝ)) * ZD1 βD_cert := by
    rw [paramA_def]; exact f1_2DHi_sound hc1_le hc2_le h1Lo h1Hi h2Lo h2Hi 14149
  have hf14114 := f1_2DHi_sound hc1_le hc2_le h1Lo h1Hi h2Lo h2Hi 14114
  have hf14219 := f1_2DHi_sound hc1_le hc2_le h1Lo h1Hi h2Lo h2Hi 14219
  have hM4_1 : ∀ s : ℤ, (s = 14114 ∨ s = 14149 ∨ s = 14184 ∨ s = 14219) →
      F1 βD_cert s ≤ ((M4N : ℝ) / (SC : ℝ)) * ZD1 βD_cert := by
    intro s hs
    have hZD_nn := (ZD1_pos βD_cert).le
    have hfA' : F1 βD_cert 14149 ≤ ((fAN : ℝ) / (SC : ℝ)) * ZD1 βD_cert := by
      rwa [paramA_def] at hfA
    have hfB' : F1 βD_cert 14184 ≤ ((fBN : ℝ) / (SC : ℝ)) * ZD1 βD_cert := by
      rwa [paramB_def] at hfB
    rcases hs with rfl | rfl | rfl | rfl
    · exact hf14114.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _))) SC_pos.le) hZD_nn)
    · exact hfA'.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _))) SC_pos.le) hZD_nn)
    · exact hfB'.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _))) SC_pos.le) hZD_nn)
    · exact hf14219.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _))) SC_pos.le) hZD_nn)
  have hM4_2 : ∀ s : ℤ, 28298 ≤ s.natAbs → F1 βD_cert s ≤ ((M4N : ℝ) / (SC : ℝ)) ^ 2 * ZD1 βD_cert := by
    intro s hs
    have h1 := clean_envelope_cert 28298 (by omega) h2Hi (by omega) le_rfl 1 s le_rfl (by omega)
    rw [pow_one] at h1
    have h2 : (rho28298N : ℝ) / (SC : ℝ) ≤ ((M4N : ℝ) / (SC : ℝ)) ^ 2 := by
      rw [sq]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hrho28_nat) SC_pos.le).trans (mulLo_le M4N M4N)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (ZD1_pos βD_cert).le)
  have hrhoMid : ∀ (k : ℕ) (s : ℤ), 1 ≤ k → 13834 * (k : ℤ) ≤ (s.natAbs : ℤ) →
      F1 βD_cert s ≤ ((1 : ℝ) / 100000) ^ k * ZD1 βD_cert := by
    intro k s hk hs
    have h1 := clean_envelope_cert 13834 (by omega) h2Hi (by omega) le_rfl k s hk (by omega)
    have h2 : (rhoMidN : ℝ) / (SC : ℝ) ≤ (1 : ℝ) / 100000 := by
      rw [div_le_div_iff₀ SC_pos (by norm_num)]
      have : (rhoMidN : ℝ) * 100000 ≤ (SC : ℝ) := by exact_mod_cast hrhoMid_nat
      linarith only [this]
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 k) (ZD1_pos βD_cert).le)
  have hrho22 : ∀ (k : ℕ) (s : ℤ), 1 ≤ k → 8514 * (k : ℤ) ≤ (s.natAbs : ℤ) →
      F1 βD_cert s ≤ ((rho22N : ℝ) / (SC : ℝ)) ^ k * ZD1 βD_cert := by
    intro k s hk hs
    exact clean_envelope_cert 8514 (by omega) h2Hi (by omega) le_rfl k s hk (by omega)
  have hf35_lt1 : (f35N : ℝ) / (SC : ℝ) < 1 := (div_lt_one SC_pos).mpr (by exact_mod_cast hf35_lt)
  have hrho22_pos : 0 < (rho22N : ℝ) / (SC : ℝ) := div_pos (by exact_mod_cast hrho22_nat.1) SC_pos
  have hrho22_le : (rho22N : ℝ) / (SC : ℝ) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ SC_pos (by norm_num)]
    have : (rho22N : ℝ) * 6 ≤ (SC : ℝ) := by exact_mod_cast hrho22_nat.2
    linarith only [this]
  rcases pairMinSum_cert_bounds with ⟨hfD2, hfD3, hfD4, hfD5⟩
  have hmaster := ZDiff_c3eAlphabet_master_lower_bound βD_cert_pos hfD2 hfD3 hfD4 hfD5
    hfB hfA hf35 hf35_lt1 (by positivity) hM4_1 hM4_2 (by norm_num) hrhoMid hrho22_pos hrho22_le hrho22
  have hv2_le : ((fBN : ℝ) / (SC : ℝ)) * ((fAN : ℝ) / (SC : ℝ)) * ((f35N : ℝ) / (SC : ℝ)) ^ 4 /
      (1 - (f35N : ℝ) / (SC : ℝ)) ≤ (cV2Tail : ℝ) / (SC : ℝ) := by
    have h1m : 1 - (f35N : ℝ) / (SC : ℝ) = ((SC - f35N : ℕ) : ℝ) / (SC : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hf35_lt), sub_div, div_self SC_pos.ne']
    have hnum_le : ((fBN : ℝ) / (SC : ℝ)) * ((fAN : ℝ) / (SC : ℝ)) * ((f35N : ℝ) / (SC : ℝ)) ^ 4 ≤
        (mulHi (mulHi fBN fAN) (mulHi (mulHi f35N f35N) (mulHi f35N f35N)) : ℝ) / (SC : ℝ) := by
      have p1 : ((fBN : ℝ) / (SC : ℝ)) * ((fAN : ℝ) / (SC : ℝ)) ≤ (mulHi fBN fAN : ℝ) / (SC : ℝ) := le_mulHi _ _
      have p2 : ((f35N : ℝ) / (SC : ℝ)) ^ 2 ≤ (mulHi f35N f35N : ℝ) / (SC : ℝ) := by rw [sq]; exact le_mulHi _ _
      have p4 : ((f35N : ℝ) / (SC : ℝ)) ^ 4 ≤ (mulHi (mulHi f35N f35N) (mulHi f35N f35N) : ℝ) / (SC : ℝ) := by
        rw [show ((f35N : ℝ) / (SC : ℝ)) ^ 4 = ((f35N : ℝ) / (SC : ℝ)) ^ 2 * ((f35N : ℝ) / (SC : ℝ)) ^ 2 by ring]
        exact (mul_le_mul p2 p2 (by positivity) (by positivity)).trans (le_mulHi _ _)
      exact (mul_le_mul p1 p4 (by positivity) (by positivity)).trans (le_mulHi _ _)
    rw [h1m]
    have hSCmf : 0 < SC - f35N := Nat.sub_pos_of_lt hf35_lt
    have hdiv := (div_le_div_of_nonneg_right hnum_le (div_nonneg (Nat.cast_nonneg _) SC_pos.le)).trans
      ((le_of_eq (div_div_div_cancel_right₀ SC_pos.ne' _ _)).trans (le_divHi _ hSCmf))
    exact hdiv.trans (div_le_div_of_nonneg_right (by exact_mod_cast hv2t_nat) SC_pos.le)
  have hv4_le : (1 / 2 : ℝ) * ((Nat.choose 65 2 : ℕ) : ℝ) ^ 2 * ((M4N : ℝ) / (SC : ℝ)) ^ 4 ≤
      (cV4 : ℝ) / (SC : ℝ) := by
    have hch : Nat.choose 65 2 = 2080 := by decide +kernel
    rw [hch]
    have p2 : ((M4N : ℝ) / (SC : ℝ)) ^ 2 ≤ (mulHi M4N M4N : ℝ) / (SC : ℝ) := by rw [sq]; exact le_mulHi _ _
    have p4 : ((M4N : ℝ) / (SC : ℝ)) ^ 4 ≤ (mulHi (mulHi M4N M4N) (mulHi M4N M4N) : ℝ) / (SC : ℝ) := by
      rw [show ((M4N : ℝ) / (SC : ℝ)) ^ 4 = ((M4N : ℝ) / (SC : ℝ)) ^ 2 * ((M4N : ℝ) / (SC : ℝ)) ^ 2 by ring]
      exact (mul_le_mul p2 p2 (by positivity) (by positivity)).trans (le_mulHi _ _)
    have hnat : 2080 * 2080 * mulHi (mulHi M4N M4N) (mulHi M4N M4N) ≤ 2 * cV4 :=
      (le_half_ceil_mul2 _).trans (Nat.mul_le_mul_left 2 hv4_nat)
    have hr : (2080 : ℝ) ^ 2 * (mulHi (mulHi M4N M4N) (mulHi M4N M4N) : ℝ) ≤ 2 * (cV4 : ℝ) := by
      have : ((2080 * 2080 * mulHi (mulHi M4N M4N) (mulHi M4N M4N) : ℕ) : ℝ) ≤ ((2 * cV4 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this; linarith only [this]
    have hstep : (1 / 2 : ℝ) * (2080 : ℝ) ^ 2 * ((M4N : ℝ) / (SC : ℝ)) ^ 4 ≤
        (1 / 2 : ℝ) * (2080 : ℝ) ^ 2 * ((mulHi (mulHi M4N M4N) (mulHi M4N M4N) : ℝ) / (SC : ℝ)) :=
      mul_le_mul_of_nonneg_left p4 (by positivity)
    refine hstep.trans ?_
    rw [show (1 / 2 : ℝ) * (2080 : ℝ) ^ 2 * ((mulHi (mulHi M4N M4N) (mulHi M4N M4N) : ℝ) / (SC : ℝ)) =
          ((2080 : ℝ) ^ 2 * (mulHi (mulHi M4N M4N) (mulHi M4N M4N) : ℝ)) / (2 * (SC : ℝ)) by ring,
        div_le_div_iff₀ (mul_pos (by norm_num) SC_pos) SC_pos]
    nlinarith only [hr, SC_pos]
  have hvmid_le : (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 3 10, ((Nat.choose (63 + m) m : ℕ) : ℝ) ^ 2 *
      ((1 : ℝ) / 100000) ^ (2 * m)) ≤ (cVmid : ℝ) / (SC : ℝ) := by
    have hIcc : Finset.Icc (3 : ℕ) 10 = {3, 4, 5, 6, 7, 8, 9, 10} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]
    dsimp only [cVmid]; rw [SC_def]; norm_num [Nat.choose]
  have hvhi_le : (1 / 2 : ℝ) * (6 * ((rho22N : ℝ) / (SC : ℝ))) ^ 22 * (7 / 5 : ℝ) ^ 64 ≤
      (cVhi : ℝ) / (SC : ℝ) := by
    have hp := powHiNat_sound (base := 6 * rho22N) (x := 6 * ((rho22N : ℝ) / (SC : ℝ)))
      (by positivity) (le_of_eq (by push_cast; rw [mul_div_assoc])) 22
    have hden5_pos : 0 < 2 * 5 ^ 64 := by positivity
    have hnat : powHiNat (6 * rho22N) 22 * 7 ^ 64 ≤ cVhi * (2 * 5 ^ 64) :=
      (le_ceil_div_mul _ _ hden5_pos).trans (Nat.mul_le_mul_right _ hvhi_nat)
    have hr : (powHiNat (6 * rho22N) 22 : ℝ) * (7 : ℝ) ^ 64 ≤ (cVhi : ℝ) * (2 * (5 : ℝ) ^ 64) := by
      have : ((powHiNat (6 * rho22N) 22 * 7 ^ 64 : ℕ) : ℝ) ≤ ((cVhi * (2 * 5 ^ 64) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    have hstep : (1 / 2 : ℝ) * (6 * ((rho22N : ℝ) / (SC : ℝ))) ^ 22 * (7 / 5 : ℝ) ^ 64 ≤
        (1 / 2 : ℝ) * ((powHiNat (6 * rho22N) 22 : ℝ) / (SC : ℝ)) * (7 / 5 : ℝ) ^ 64 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
    refine hstep.trans ?_
    rw [div_pow, show (1 / 2 : ℝ) * ((powHiNat (6 * rho22N) 22 : ℝ) / (SC : ℝ)) * ((7 : ℝ) ^ 64 / (5 : ℝ) ^ 64) =
          ((powHiNat (6 * rho22N) 22 : ℝ) * (7 : ℝ) ^ 64) / ((SC : ℝ) * (2 * (5 : ℝ) ^ 64)) by ring,
        div_le_div_iff₀ (mul_pos SC_pos (by positivity)) SC_pos]
    nlinarith only [hr, SC_pos]
  have hsum_ad : 63 * ((cFD2 : ℝ) / (SC : ℝ)) + 62 * ((cFD3 : ℝ) / (SC : ℝ)) + 61 * ((cFD4 : ℝ) / (SC : ℝ)) +
      60 * ((cFD5 : ℝ) / (SC : ℝ)) + 59 * (((fBN : ℝ) / (SC : ℝ)) * ((fAN : ℝ) / (SC : ℝ)) *
        ((f35N : ℝ) / (SC : ℝ)) ^ 4 / (1 - (f35N : ℝ) / (SC : ℝ))) +
      (1 / 2 : ℝ) * ((Nat.choose 65 2 : ℕ) : ℝ) ^ 2 * ((M4N : ℝ) / (SC : ℝ)) ^ 4 +
      (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 3 10, ((Nat.choose (63 + m) m : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 100000) ^ (2 * m)) +
      (1 / 2 : ℝ) * (6 * ((rho22N : ℝ) / (SC : ℝ))) ^ 22 * (7 / 5 : ℝ) ^ 64 ≤ (cADHi : ℝ) / (SC : ℝ) := by
    have hnat_r : (63 * (cFD2 : ℝ) + 62 * (cFD3 : ℝ) + 61 * (cFD4 : ℝ) + 60 * (cFD5 : ℝ) +
        59 * (cV2Tail : ℝ) + (cV4 : ℝ) + (cVmid : ℝ) + (cVhi : ℝ)) / (SC : ℝ) ≤ (cADHi : ℝ) / (SC : ℝ) := by
      have : (63 * cFD2 + 62 * cFD3 + 61 * cFD4 + 60 * cFD5 + 59 * cV2Tail + cV4 + cVmid + cVhi : ℝ) ≤ (cADHi : ℝ) := by
        exact_mod_cast haD_nat
      exact div_le_div_of_nonneg_right this SC_pos.le
    have hrew : (63 * (cFD2 : ℝ) + 62 * (cFD3 : ℝ) + 61 * (cFD4 : ℝ) + 60 * (cFD5 : ℝ) +
        59 * (cV2Tail : ℝ) + (cV4 : ℝ) + (cVmid : ℝ) + (cVhi : ℝ)) / (SC : ℝ) =
      63 * ((cFD2 : ℝ) / (SC : ℝ)) + 62 * ((cFD3 : ℝ) / (SC : ℝ)) + 61 * ((cFD4 : ℝ) / (SC : ℝ)) +
      60 * ((cFD5 : ℝ) / (SC : ℝ)) + 59 * ((cV2Tail : ℝ) / (SC : ℝ)) + (cV4 : ℝ) / (SC : ℝ) +
      (cVmid : ℝ) / (SC : ℝ) + (cVhi : ℝ) / (SC : ℝ) := by ring
    rw [hrew] at hnat_r
    linarith only [hnat_r, hv2_le, hv4_le, hvmid_le, hvhi_le]
  have h1mAD_nn : 0 ≤ 1 - (cADHi : ℝ) / (SC : ℝ) := by
    have : (cADHi : ℝ) ≤ (SC : ℝ) := by exact_mod_cast (by decide +kernel : cADHi ≤ SC)
    rw [sub_nonneg, div_le_one SC_pos]; exact this
  have hpow_ge : ((cZD1Lo : ℝ) / (SC : ℝ)) ^ 64 ≤ (ZD1 βD_cert) ^ paramL := by
    rw [paramL_def]; exact pow_le_pow_left₀ (by positivity) ZD1_cert_lower_bound 64
  exact (mul_le_mul hpow_ge (by linarith only [hsum_ad]) h1mAD_nn (pow_nonneg (ZD1_pos βD_cert).le _)).trans hmaster

private theorem ZDiff_cert_lower_bound :
    ((cZD1Lo : ℝ) / (SC : ℝ)) ^ 64 * (1 - (cADHi : ℝ) / (SC : ℝ)) ≤ ZDiff c3eAlphabet βD_cert := by
  have hck : checkMasterTailCertCore (buildPowLo cSq1Lo 550) (buildPowHi cSq1Hi 550)
      (buildPowLo cSq2Lo 550) (buildPowHi cSq2Hi 550) = true := by
    have h := checkMasterTailCert_ok; dsimp only [checkMasterTailCert] at h
    rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq] at h; exact h
  exact ZDiff_cert_lower_bound_aux _ _ _ _ hck
    (buildPowLo_sound (by decide +kernel : cSq1Lo ≤ SC) sq1_bounds.1 550)
    (buildPowHi_sound (by decide +kernel : cSq1Hi ≤ SC) (Real.exp_pos _).le sq1_bounds.2 550)
    (buildPowLo_sound (by decide +kernel : cSq2Lo ≤ SC) sq2_bounds.1 550)
    (buildPowHi_sound (by decide +kernel : cSq2Hi ≤ SC) (Real.exp_pos _).le sq2_bounds.2 550)

private theorem final_log_verdict :
    cRNum * (64 * (3 * logFpHi 2 1 34 + logFpHi cZS1Hi (8 * SC) 26) - logFpLo SC (SC - cASLo) 3) <
    cRDen * (64 * (4 * logFpLo 2 1 34 + logFpLo cZD1Lo (16 * SC) 26) - logFpHi SC (SC - cADHi) 3) ∧
    logFpLo SC (SC - cASLo) 3 ≤ 64 * (3 * logFpHi 2 1 34 + logFpHi cZS1Hi (8 * SC) 26) ∧
    logFpHi SC (SC - cADHi) 3 ≤ 64 * (4 * logFpLo 2 1 34 + logFpLo cZD1Lo (16 * SC) 26) := by
  decide +kernel

theorem ZSum_rpow_lt_ZDiff_cert :
    (ZSum c3eAlphabet βS_cert) ^ R_cert < ZDiff c3eAlphabet βD_cert := by
  have hZS_pos : 0 < ZSum c3eAlphabet βS_cert := ZSum_pos c3eAlphabet βS_cert
  have hZD_pos : 0 < ZDiff c3eAlphabet βD_cert := ZDiff_pos c3eAlphabet βD_cert
  rw [Real.rpow_def_of_pos hZS_pos]
  rw [← Real.log_lt_log_iff (Real.exp_pos _) hZD_pos, Real.log_exp]
  have hln2 := logFp_bounds (a := 2) (b := 1) (by omega) (by omega) 34
  have hlnZS := logFp_bounds (a := cZS1Hi) (b := 8 * SC) (by decide +kernel) (by decide +kernel) 26
  have hlnZD := logFp_bounds (a := cZD1Lo) (b := 16 * SC) (by decide +kernel) (by decide +kernel) 26
  have hlnAS := logFp_bounds (a := SC) (b := SC - cASLo) (by decide +kernel) (by decide +kernel) 3
  have hlnAD := logFp_bounds (a := SC) (b := SC - cADHi) (by decide +kernel) (by decide +kernel) 3
  have h1mAS_pos : 0 < 1 - (cASLo : ℝ) / (SC : ℝ) := by
    have : (cASLo : ℝ) < (SC : ℝ) := by exact_mod_cast (by decide +kernel : cASLo < SC)
    rw [sub_pos, div_lt_one SC_pos]; exact this
  have h1mAD_pos : 0 < 1 - (cADHi : ℝ) / (SC : ℝ) := by
    have : (cADHi : ℝ) < (SC : ℝ) := by exact_mod_cast (by decide +kernel : cADHi < SC)
    rw [sub_pos, div_lt_one SC_pos]; exact this
  have hlog_ZS_ub : Real.log (ZSum c3eAlphabet βS_cert) ≤
      (64 * (3 * (logFpHi 2 1 34 : ℝ) + (logFpHi cZS1Hi (8 * SC) 26 : ℝ)) -
        (logFpLo SC (SC - cASLo) 3 : ℝ)) / (SC2 : ℝ) := by
    have h1 := Real.log_le_log hZS_pos ZSum_cert_upper_bound
    have hZS1_pos : 0 < (cZS1Hi : ℝ) / (SC : ℝ) := div_pos (by exact_mod_cast (by decide +kernel : 0 < cZS1Hi)) SC_pos
    rw [Real.log_mul (pow_pos hZS1_pos 64).ne' h1mAS_pos.ne', Real.log_pow] at h1
    have hsplit1 : Real.log ((cZS1Hi : ℝ) / (SC : ℝ)) =
        3 * Real.log ((2 : ℕ) / (1 : ℕ)) + Real.log ((cZS1Hi : ℝ) / ((8 * SC : ℕ) : ℝ)) := by
      have hrat : (cZS1Hi : ℝ) / (SC : ℝ) = ((2 : ℝ) ^ 3) * ((cZS1Hi : ℝ) / ((8 * SC : ℕ) : ℝ)) := by
        push_cast; field_simp [SC_pos.ne']; ring
      have hZS1_8_pos : 0 < (cZS1Hi : ℝ) / ((8 * SC : ℕ) : ℝ) :=
        div_pos (by exact_mod_cast (by decide +kernel : 0 < cZS1Hi))
          (by exact_mod_cast (by decide +kernel : 0 < 8 * SC))
      rw [hrat, Real.log_mul (by positivity : (2 : ℝ) ^ 3 ≠ 0) hZS1_8_pos.ne', Real.log_pow]; norm_num
    have hsplit2 : Real.log (1 - (cASLo : ℝ) / (SC : ℝ)) =
        -Real.log ((SC : ℝ) / ((SC - cASLo : ℕ) : ℝ)) := by
      have hrat : 1 - (cASLo : ℝ) / (SC : ℝ) = ((SC : ℝ) / ((SC - cASLo : ℕ) : ℝ))⁻¹ := by
        have hle : cASLo ≤ SC := by decide +kernel
        rw [Nat.cast_sub hle, inv_div, sub_div, div_self SC_pos.ne']
      rw [hrat, Real.log_inv]
    rw [hsplit1, hsplit2] at h1
    have h2 : (64 : ℝ) * (3 * Real.log ((2 : ℕ) / (1 : ℕ)) + Real.log ((cZS1Hi : ℝ) / ((8 * SC : ℕ) : ℝ))) +
        -Real.log ((SC : ℝ) / ((SC - cASLo : ℕ) : ℝ)) ≤
        (64 * (3 * (logFpHi 2 1 34 : ℝ) + (logFpHi cZS1Hi (8 * SC) 26 : ℝ)) -
          (logFpLo SC (SC - cASLo) 3 : ℝ)) / (SC2 : ℝ) := by
      have hrew : (64 * (3 * (logFpHi 2 1 34 : ℝ) + (logFpHi cZS1Hi (8 * SC) 26 : ℝ)) -
            (logFpLo SC (SC - cASLo) 3 : ℝ)) / (SC2 : ℝ) =
          64 * (3 * ((logFpHi 2 1 34 : ℝ) / (SC2 : ℝ)) + ((logFpHi cZS1Hi (8 * SC) 26 : ℝ) / (SC2 : ℝ))) -
            ((logFpLo SC (SC - cASLo) 3 : ℝ) / (SC2 : ℝ)) := by ring
      rw [hrew]; linarith only [hln2.2, hlnZS.2, hlnAS.1]
    exact h1.trans h2
  have hlog_ZD_lb : (64 * (4 * (logFpLo 2 1 34 : ℝ) + (logFpLo cZD1Lo (16 * SC) 26 : ℝ)) -
        (logFpHi SC (SC - cADHi) 3 : ℝ)) / (SC2 : ℝ) ≤ Real.log (ZDiff c3eAlphabet βD_cert) := by
    have hZD1_pos : 0 < (cZD1Lo : ℝ) / (SC : ℝ) := div_pos (by exact_mod_cast (by decide +kernel : 0 < cZD1Lo)) SC_pos
    have h1 := Real.log_le_log (mul_pos (pow_pos hZD1_pos 64) h1mAD_pos) ZDiff_cert_lower_bound
    rw [Real.log_mul (pow_pos hZD1_pos 64).ne' h1mAD_pos.ne', Real.log_pow] at h1
    have hsplit1 : Real.log ((cZD1Lo : ℝ) / (SC : ℝ)) =
        4 * Real.log ((2 : ℕ) / (1 : ℕ)) + Real.log ((cZD1Lo : ℝ) / ((16 * SC : ℕ) : ℝ)) := by
      have hrat : (cZD1Lo : ℝ) / (SC : ℝ) = ((2 : ℝ) ^ 4) * ((cZD1Lo : ℝ) / ((16 * SC : ℕ) : ℝ)) := by
        push_cast; field_simp [SC_pos.ne']; ring
      have hZD1_16_pos : 0 < (cZD1Lo : ℝ) / ((16 * SC : ℕ) : ℝ) :=
        div_pos (by exact_mod_cast (by decide +kernel : 0 < cZD1Lo))
          (by exact_mod_cast (by decide +kernel : 0 < 16 * SC))
      rw [hrat, Real.log_mul (by positivity : (2 : ℝ) ^ 4 ≠ 0) hZD1_16_pos.ne', Real.log_pow]; norm_num
    have hsplit2 : Real.log (1 - (cADHi : ℝ) / (SC : ℝ)) =
        -Real.log ((SC : ℝ) / ((SC - cADHi : ℕ) : ℝ)) := by
      have hrat : 1 - (cADHi : ℝ) / (SC : ℝ) = ((SC : ℝ) / ((SC - cADHi : ℕ) : ℝ))⁻¹ := by
        have hle : cADHi ≤ SC := by decide +kernel
        rw [Nat.cast_sub hle, inv_div, sub_div, div_self SC_pos.ne']
      rw [hrat, Real.log_inv]
    rw [hsplit1, hsplit2] at h1
    have h2 : (64 * (4 * (logFpLo 2 1 34 : ℝ) + (logFpLo cZD1Lo (16 * SC) 26 : ℝ)) -
          (logFpHi SC (SC - cADHi) 3 : ℝ)) / (SC2 : ℝ) ≤
        (64 : ℝ) * (4 * Real.log ((2 : ℕ) / (1 : ℕ)) + Real.log ((cZD1Lo : ℝ) / ((16 * SC : ℕ) : ℝ))) +
        -Real.log ((SC : ℝ) / ((SC - cADHi : ℕ) : ℝ)) := by
      have hrew : (64 * (4 * (logFpLo 2 1 34 : ℝ) + (logFpLo cZD1Lo (16 * SC) 26 : ℝ)) -
            (logFpHi SC (SC - cADHi) 3 : ℝ)) / (SC2 : ℝ) =
          64 * (4 * ((logFpLo 2 1 34 : ℝ) / (SC2 : ℝ)) + ((logFpLo cZD1Lo (16 * SC) 26 : ℝ) / (SC2 : ℝ))) -
            ((logFpHi SC (SC - cADHi) 3 : ℝ) / (SC2 : ℝ)) := by ring
      rw [hrew]; linarith only [hln2.1, hlnZD.1, hlnAD.2]
    exact h2.trans h1
  have hgap_nat := final_log_verdict.1
  have hgap_r : (cRNum : ℝ) * (64 * (3 * (logFpHi 2 1 34 : ℝ) + (logFpHi cZS1Hi (8 * SC) 26 : ℝ)) -
        (logFpLo SC (SC - cASLo) 3 : ℝ)) <
      (cRDen : ℝ) * (64 * (4 * (logFpLo 2 1 34 : ℝ) + (logFpLo cZD1Lo (16 * SC) 26 : ℝ)) -
        (logFpHi SC (SC - cADHi) 3 : ℝ)) := by
    have hcast : ((cRNum * (64 * (3 * logFpHi 2 1 34 + logFpHi cZS1Hi (8 * SC) 26) -
        logFpLo SC (SC - cASLo) 3) : ℕ) : ℝ) <
        ((cRDen * (64 * (4 * logFpLo 2 1 34 + logFpLo cZD1Lo (16 * SC) 26) -
          logFpHi SC (SC - cADHi) 3) : ℕ) : ℝ) := by exact_mod_cast hgap_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub final_log_verdict.2.1, Nat.cast_sub final_log_verdict.2.2] at hcast
    push_cast at hcast; exact hcast
  have hR_pos : 0 < R_cert := by linarith only [R_cert_gt_one]
  have hmul_le : Real.log (ZSum c3eAlphabet βS_cert) * R_cert ≤
      ((64 * (3 * (logFpHi 2 1 34 : ℝ) + (logFpHi cZS1Hi (8 * SC) 26 : ℝ)) -
        (logFpLo SC (SC - cASLo) 3 : ℝ)) / (SC2 : ℝ)) * R_cert :=
    mul_le_mul_of_nonneg_right hlog_ZS_ub hR_pos.le
  have hstrict : ((64 * (3 * (logFpHi 2 1 34 : ℝ) + (logFpHi cZS1Hi (8 * SC) 26 : ℝ)) -
        (logFpLo SC (SC - cASLo) 3 : ℝ)) / (SC2 : ℝ)) * R_cert <
      (64 * (4 * (logFpLo 2 1 34 : ℝ) + (logFpLo cZD1Lo (16 * SC) 26 : ℝ)) -
        (logFpHi SC (SC - cADHi) 3 : ℝ)) / (SC2 : ℝ) := by
    dsimp only [R_cert]; rw [paramRNum_def, paramRDen_def]
    have hcRDen_pos : (0 : ℝ) < (cRDen : ℝ) := by dsimp only [cRDen]; positivity
    change ((64 * (3 * (logFpHi 2 1 34 : ℝ) + (logFpHi cZS1Hi (8 * SC) 26 : ℝ)) -
        (logFpLo SC (SC - cASLo) 3 : ℝ)) / (SC2 : ℝ)) * ((cRNum : ℝ) / (cRDen : ℝ)) < _
    rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos SC2_pos hcRDen_pos) SC2_pos]
    nlinarith only [hgap_r, SC2_pos]
  exact (hmul_le.trans_lt hstrict).trans_le hlog_ZD_lb

theorem c3e_finset_record :
    ∃ S : Finset ℤ, S.Nonempty ∧
      ((S + S).card : ℝ) ^ ((paramRNum : ℝ) / (paramRDen : ℝ)) < ((S - S).card : ℝ) :=
  exists_finset_diff_gt_sum_rpow c3eAlphabet
    (by have h := R_cert_gt_one; dsimp only [R_cert] at h; linarith only [h])
    βS_cert_pos.le ZSum_rpow_lt_ZDiff_cert

theorem c3e_nat_record :
    ∃ S : Finset ℤ, S.Nonempty ∧ 2 ≤ (S + S).card ∧
      (S - S).card ^ paramRDen > (S + S).card ^ paramRNum := by
  rcases c3e_finset_record with ⟨S, hSne, hlt⟩
  have hSadd_ge2 : 2 ≤ (S + S).card := by
    by_contra h1
    have hpos : 0 < (S + S).card := Finset.card_pos.mpr (by
      rcases hSne with ⟨u, hu⟩; exact ⟨u + u, Finset.add_mem_add hu hu⟩)
    have hcard1 : (S + S).card = 1 := by omega
    have hS1 : S.card = 1 := by
      rcases hSne with ⟨u, hu⟩
      have hinj : S.image (· + u) ⊆ S + S := fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact Finset.add_mem_add hx hu
      have hle : S.card ≤ (S + S).card := by
        rw [← Finset.card_image_of_injective S (add_left_injective u)]
        exact Finset.card_le_card hinj
      have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    rcases Finset.card_eq_one.mp hS1 with ⟨u, rfl⟩
    simp at hlt
  have hden_pos : (0 : ℝ) < (paramRDen : ℝ) := by rw [paramRDen_def]; positivity
  have hpow : (((S + S).card : ℝ) ^ ((paramRNum : ℝ) / (paramRDen : ℝ))) ^ (paramRDen : ℝ) <
      ((S - S).card : ℝ) ^ (paramRDen : ℝ) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt hden_pos
  rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hden_pos.ne',
      Real.rpow_natCast, Real.rpow_natCast] at hpow
  exact ⟨S, hSne, hSadd_ge2, by exact_mod_cast hpow⟩

end C3eDual

end
