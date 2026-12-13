module

public import SumDiffUpperBound.FinProbSpaces
public import SumDiffUpperBound.Submodularity
public import SumDiffUpperBound.ConditionalCopy
public import SumDiffUpperBound.MultiscalePacking


@[expose] public section

open scoped BigOperators Pointwise
open Finset

namespace C3aGHR

lemma one_scale {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hB : B.Nonempty) {lam : ℝ} (hlam : 1 ≤ lam)
    (hpair : ∀ X ⊆ A, ((X - B).card : ℝ) ≤ ((X + B).card : ℝ) ^ lam)
    (h : ℕ) (_hh : 1 ≤ h) :
    ((A - B).card : ℝ) * (((h • B - h • B).card : ℝ)) ≤
      (((4 * h) • B - (4 * h) • B).card : ℝ) ^ (2 - 1 / lam) * ((A + B).card : ℝ) := by
  set D := h • B - h • B
  have hD : D.Nonempty := (nsmul_nonempty hB h).sub (nsmul_nonempty hB h)
  have hloc := localisation A B D hD hlam hpair
  have hDDB : D - D - B = (2 * h) • B - (2 * h + 1) • B := by
    ext x; simp only [D, Finset.mem_sub]; constructor
    · rintro ⟨_, ⟨_, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, _, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩, b, hb, rfl⟩
      refine ⟨u₁ + v₂, ?_, v₁ + u₂ + b, ?_, by abel⟩
      · rw [two_mul, add_nsmul]; exact Finset.add_mem_add hu₁ hv₂
      · rw [add_nsmul, two_mul, add_nsmul, one_nsmul]
        exact Finset.add_mem_add (Finset.add_mem_add hv₁ hu₂) hb
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [two_mul, add_nsmul] at hu; rw [add_nsmul, two_mul, add_nsmul, one_nsmul] at hv
      rcases Finset.mem_add.mp hu with ⟨u₁, hu₁, v₂, hv₂, rfl⟩
      rcases Finset.mem_add.mp hv with ⟨w, hw, b, hb, rfl⟩
      rcases Finset.mem_add.mp hw with ⟨v₁, hv₁, u₂, hu₂, rfl⟩
      exact ⟨(u₁ - v₁) - (u₂ - v₂),
        ⟨u₁ - v₁, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, u₂ - v₂, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩,
        b, hb, by abel⟩
  have hDDDB : D - D + D - B = (3 * h) • B - (3 * h + 1) • B := by
    ext x; simp only [D, Finset.mem_sub, Finset.mem_add]
    have h3 : 3 * h = h + h + h := by omega
    have h31 : 3 * h + 1 = h + h + h + 1 := by omega
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, _, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩,
        _, ⟨u₃, hu₃, v₃, hv₃, rfl⟩, rfl⟩, b, hb, rfl⟩
      refine ⟨u₁ + v₂ + u₃, ?_, v₁ + u₂ + v₃ + b, ?_, by abel⟩
      · rw [h3, add_nsmul, add_nsmul]; exact Finset.add_mem_add (Finset.add_mem_add hu₁ hv₂) hu₃
      · rw [h31, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
        exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add hv₁ hu₂) hv₃) hb
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [h3, add_nsmul, add_nsmul] at hu; rw [h31, add_nsmul, add_nsmul, add_nsmul, one_nsmul] at hv
      rcases Finset.mem_add.mp hu with ⟨w₁, hw₁, u₃, hu₃, rfl⟩
      rcases Finset.mem_add.mp hw₁ with ⟨u₁, hu₁, v₂, hv₂, rfl⟩
      rcases Finset.mem_add.mp hv with ⟨w₂, hw₂, b, hb, rfl⟩
      rcases Finset.mem_add.mp hw₂ with ⟨w₃, hw₃, v₃, hv₃, rfl⟩
      rcases Finset.mem_add.mp hw₃ with ⟨v₁, hv₁, u₂, hu₂, rfl⟩
      exact ⟨((u₁ - v₁) - (u₂ - v₂)) + (u₃ - v₃),
        ⟨(u₁ - v₁) - (u₂ - v₂),
          ⟨u₁ - v₁, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, u₂ - v₂, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩,
          u₃ - v₃, ⟨u₃, hu₃, v₃, hv₃, rfl⟩, rfl⟩,
        b, hb, by abel⟩
  have hc1 : ((D - D - B).card : ℝ) ≤ (((4 * h) • B - (4 * h) • B).card : ℝ) := by
    rw [hDDB]; exact_mod_cast card_nsmul_sub_nsmul_mono hB (by omega) (by omega)
  have hc2 : ((D - D + D - B).card : ℝ) ≤ (((4 * h) • B - (4 * h) • B).card : ℝ) := by
    rw [hDDDB]; exact_mod_cast card_nsmul_sub_nsmul_mono hB (by omega) (by omega)
  have hexp : 0 ≤ 1 - 1 / lam := by
    have : 1 / lam ≤ 1 := by rw [div_le_one (by linarith)]; exact hlam
    linarith
  have hM4_pos : 0 < (((4 * h) • B - (4 * h) • B).card : ℝ) := by
    exact_mod_cast ((nsmul_nonempty hB (4 * h)).sub (nsmul_nonempty hB (4 * h))).card_pos
  have hc1_pow : ((D - D - B).card : ℝ) ^ (1 - 1 / lam) ≤
      (((4 * h) • B - (4 * h) • B).card : ℝ) ^ (1 - 1 / lam) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hc1 hexp
  have hcomb : (((4 * h) • B - (4 * h) • B).card : ℝ) ^ (1 - 1 / lam) *
      (((4 * h) • B - (4 * h) • B).card : ℝ) =
      (((4 * h) • B - (4 * h) • B).card : ℝ) ^ (2 - 1 / lam) := by
    conv_lhs => rhs; rw [← Real.rpow_one (((4 * h) • B - (4 * h) • B).card : ℝ)]
    rw [← Real.rpow_add hM4_pos]; congr 1; ring
  calc ((A - B).card : ℝ) * (D.card : ℝ)
      ≤ ((D - D - B).card : ℝ) ^ (1 - 1 / lam) * ((A + B).card : ℝ) * ((D - D + D - B).card : ℝ) := hloc
    _ ≤ (((4 * h) • B - (4 * h) • B).card : ℝ) ^ (1 - 1 / lam) * ((A + B).card : ℝ) *
          (((4 * h) • B - (4 * h) • B).card : ℝ) := by gcongr
    _ = (((4 * h) • B - (4 * h) • B).card : ℝ) ^ (2 - 1 / lam) * ((A + B).card : ℝ) := by
        rw [← hcomb]; ring

theorem multiscale_inequality {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    {K lam : ℝ} (_hK_nonneg : 0 ≤ K) (hsmall : ((A + B).card : ℝ) ≤ K * (A.card : ℝ))
    (hlam : 1 ≤ lam)
    (hpair : ∀ X ⊆ A, ((X - B).card : ℝ) ≤ ((X + B).card : ℝ) ^ lam)
    (J : ℕ) :
    ((A - B).card : ℝ) ^ J ≤
      ((A + B).card : ℝ) ^ J *
        (K ^ (2 * 4 ^ J) * (A.card : ℝ)) ^ (1 + (J : ℝ) * (1 - 1 / lam)) := by
  set d := ((A - B).card : ℝ)
  set s := ((A + B).card : ℝ)
  let m : ℕ → ℝ := fun j => (((4 ^ j) • B - (4 ^ j) • B).card : ℝ)
  have hexp : 0 ≤ 1 - 1 / lam := by
    have : 1 / lam ≤ 1 := by rw [div_le_one (by linarith)]; exact hlam
    linarith
  have hm_pos : ∀ j, 0 < m j := fun j =>
    Nat.cast_pos.mpr ((nsmul_nonempty hB (4 ^ j)).sub (nsmul_nonempty hB (4 ^ j))).card_pos
  have hm_mono : ∀ j, m j ≤ m (j + 1) := fun j => by
    dsimp [m]
    exact_mod_cast card_nsmul_sub_nsmul_mono hB
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
  have hind : ∀ j : ℕ, d ^ j * m 0 ≤ s ^ j * (m j) ^ (1 + (j : ℝ) * (1 - 1 / lam)) := fun j => by
    induction j with
    | zero => simp [Real.rpow_one]
    | succ j ih =>
      have h4 : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
      have hstep : d * m j ≤ (m (j + 1)) ^ (2 - 1 / lam) * s := by
        simpa [d, s, m, h4] using one_scale A B hB hlam hpair (4 ^ j) (Nat.one_le_pow _ _ (by norm_num))
      have hm_pow := Real.rpow_le_rpow (le_of_lt (hm_pos j)) (hm_mono j)
        (mul_nonneg (Nat.cast_nonneg j) hexp)
      have hcomb : (m (j + 1)) ^ (2 - 1 / lam) * (m (j + 1)) ^ ((j : ℝ) * (1 - 1 / lam)) =
          (m (j + 1)) ^ (1 + ((j + 1 : ℕ) : ℝ) * (1 - 1 / lam)) := by
        rw [← Real.rpow_add (hm_pos (j + 1))]; congr 1; push_cast; ring
      have hmj_pow : (m j) ^ (1 + (j : ℝ) * (1 - 1 / lam)) =
          m j * (m j) ^ ((j : ℝ) * (1 - 1 / lam)) := by
        rw [Real.rpow_add (hm_pos j), Real.rpow_one]
      calc d ^ (j + 1) * m 0 = d * (d ^ j * m 0) := by ring
        _ ≤ d * (s ^ j * (m j) ^ (1 + (j : ℝ) * (1 - 1 / lam))) :=
            mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
        _ = s ^ j * (d * m j) * (m j) ^ ((j : ℝ) * (1 - 1 / lam)) := by rw [hmj_pow]; ring
        _ ≤ s ^ j * ((m (j + 1)) ^ (2 - 1 / lam) * s) * (m (j + 1)) ^ ((j : ℝ) * (1 - 1 / lam)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hstep (by positivity)) hm_pow
              (Real.rpow_nonneg (le_of_lt (hm_pos j)) _) (by positivity)
        _ = s ^ (j + 1) * (m (j + 1)) ^ (1 + ((j + 1 : ℕ) : ℝ) * (1 - 1 / lam)) := by
            rw [← hcomb]; ring
  have hm0_ge1 : (1 : ℝ) ≤ m 0 :=
    Nat.one_le_cast.mpr ((nsmul_nonempty hB 1).sub (nsmul_nonempty hB 1)).card_pos
  have hPR_rat := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B (4 ^ J) (4 ^ J)
  have hPR_real : m J ≤ (s / (A.card : ℝ)) ^ (2 * 4 ^ J) * (A.card : ℝ) := by
    have hcast : (m J : ℝ) ≤ (((((A + B).card : ℚ≥0) / (A.card : ℚ≥0)) ^ (4 ^ J + 4 ^ J) *
        (A.card : ℚ≥0) : ℚ≥0) : ℝ) := by dsimp [m]; exact_mod_cast hPR_rat
    rw [show 4 ^ J + 4 ^ J = 2 * 4 ^ J by ring] at hcast
    push_cast at hcast; exact hcast
  have hratio : s / (A.card : ℝ) ≤ K :=
    (div_le_iff₀ (by exact_mod_cast hA.card_pos)).mpr hsmall
  have hmJ_le : m J ≤ K ^ (2 * 4 ^ J) * (A.card : ℝ) :=
    hPR_real.trans (by gcongr)
  have hpow_le : (m J) ^ (1 + (J : ℝ) * (1 - 1 / lam)) ≤
      (K ^ (2 * 4 ^ J) * (A.card : ℝ)) ^ (1 + (J : ℝ) * (1 - 1 / lam)) :=
    Real.rpow_le_rpow (le_of_lt (hm_pos J)) hmJ_le (by positivity)
  calc d ^ J ≤ d ^ J * m 0 := le_mul_of_one_le_right (by positivity) hm0_ge1
    _ ≤ s ^ J * (m J) ^ (1 + (J : ℝ) * (1 - 1 / lam)) := hind J
    _ ≤ s ^ J * (K ^ (2 * 4 ^ J) * (A.card : ℝ)) ^ (1 + (J : ℝ) * (1 - 1 / lam)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

lemma one_le_of_pair_bound {lam : ℝ}
    (hpair : ∀ X Y : Finset ℤ, ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ lam) : 1 ≤ lam := by
  have h01 := hpair ({0} : Finset ℤ) ({0, 1} : Finset ℤ)
  have hc1 : (({0} : Finset ℤ) - ({0, 1} : Finset ℤ)).card = 2 := by decide
  have hc2 : (({0} : Finset ℤ) + ({0, 1} : Finset ℤ)).card = 2 := by decide
  rw [hc1, hc2] at h01; norm_cast at h01
  by_contra hlt; push Not at hlt
  have h2lt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_one] at h2lt; linarith

theorem transfer_upper_bound {lam : ℝ}
    (hpair : ∀ X Y : Finset ℤ, ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ lam) :
    1 ≤ lam ∧ BddAbove {t : ℝ | IsAdmissibleGHR t} ∧ C_3a ≤ 2 - 1 / lam := by
  have hlam : 1 ≤ lam := one_le_of_pair_bound hpair
  have hlam_pos : 0 < lam := by linarith
  have hexp_nn : 0 ≤ 1 - 1 / lam := by
    have : 1 / lam ≤ 1 := by rw [div_le_one hlam_pos]; exact hlam
    linarith
  have h_each : ∀ θ, IsAdmissibleGHR θ → θ ≤ 2 - 1 / lam := fun θ hθ => by
    obtain ⟨_, K, hK_pos, c, hc, hAB⟩ := hθ
    have h_for_J : ∀ J : ℕ, 1 ≤ J → θ ≤ 2 - 1 / lam + 1 / (J : ℝ) := fun J hJ => by
      have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
      set α := (1 + (J : ℝ) * (1 - 1 / lam)) / (J : ℝ)
      set C_J := (K ^ (2 * 4 ^ J)) ^ α
      have hKpow_pos : 0 < K ^ (2 * 4 ^ J) := pow_pos hK_pos _
      have hKpow_nn : 0 ≤ K ^ (2 * 4 ^ J) := le_of_lt hKpow_pos
      have hCJ_pos : 0 < C_J := Real.rpow_pos_of_pos hKpow_pos α
      have hα_eq : 1 + α = 2 - 1 / lam + 1 / (J : ℝ) := by
        dsimp [α]; field_simp [ne_of_gt hJ_pos]; ring
      have hα_nn : 0 ≤ α := by dsimp [α]; positivity
      apply reduction_for_fixed_K hCJ_pos _ hc hAB
      intro A B hA hB hsmall
      have hms := multiscale_inequality A B hA hB (le_of_lt hK_pos) hsmall hlam
        (fun X _ => hpair X B) J
      set d := ((A - B).card : ℝ); set s := ((A + B).card : ℝ)
      have hs_pos : 0 < s := Nat.cast_pos.mpr (hA.add hB).card_pos
      have hbase : K ^ (2 * 4 ^ J) * (A.card : ℝ) ≤ K ^ (2 * 4 ^ J) * s :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card_add_right A B hB)) hKpow_nn
      have hms2 : d ^ J ≤ s ^ J * (K ^ (2 * 4 ^ J) * s) ^ (1 + (J : ℝ) * (1 - 1 / lam)) :=
        hms.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by positivity))
          (by positivity))
      have hrth := Real.rpow_le_rpow (by positivity) hms2 (by positivity : 0 ≤ 1 / (J : ℝ))
      have hd_lhs : (d ^ J) ^ (1 / (J : ℝ)) = d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_one_div_cancel (ne_of_gt hJ_pos), Real.rpow_one]
      have hrhs_eq : (s ^ J * (K ^ (2 * 4 ^ J) * s) ^ (1 + (J : ℝ) * (1 - 1 / lam))) ^
          (1 / (J : ℝ)) = C_J * s ^ (2 - 1 / lam + 1 / (J : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast s J,
          ← Real.rpow_mul (le_of_lt hs_pos), mul_one_div_cancel (ne_of_gt hJ_pos), Real.rpow_one,
          ← Real.rpow_mul (by positivity),
          show (1 + (J : ℝ) * (1 - 1 / lam)) * (1 / (J : ℝ)) = α by dsimp [α]; ring,
          Real.mul_rpow hKpow_nn (le_of_lt hs_pos),
          show s * (C_J * s ^ α) = C_J * (s * s ^ α) by ring]
        congr 1; conv_lhs => lhs; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs_pos, hα_eq]
      rwa [hd_lhs, hrhs_eq] at hrth
    by_contra hgt; push Not at hgt
    have hε : 0 < θ - (2 - 1 / lam) := sub_pos.mpr hgt
    obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 (1 / (θ - (2 - 1 / lam))))
    have hJ1 : 1 ≤ J := by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hJ)
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
    have hinv : 1 / (J : ℝ) < θ - (2 - 1 / lam) := by
      rw [div_lt_iff₀ hJpos]
      have h1 := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hJ)
      linarith
    linarith [h_for_J J hJ1]
  refine ⟨hlam, ⟨2 - 1 / lam, h_each⟩, ?_⟩
  by_cases hne : {t : ℝ | IsAdmissibleGHR t}.Nonempty
  · exact csSup_le hne h_each
  · dsimp only [C_3a]; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    have : 1 / lam ≤ 1 := by rw [div_le_one hlam_pos]; exact hlam
    linarith

namespace CertChecker

open scoped Classical
open FinProb

def PowSpace (Ω₁ : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => PowSpace Ω₁ n × Ω₁

instance instFintypePowSpace {Ω₁ : Type u} [Fintype Ω₁] : ∀ n, Fintype (PowSpace Ω₁ n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd _ _ (instFintypePowSpace n) _

noncomputable def powProb {Ω₁ : Type u} [Fintype Ω₁] (ν : FinProb Ω₁) :
    ∀ n, FinProb (PowSpace Ω₁ n)
  | 0 => {
      p := fun _ => 1
      nonneg := fun _ => by norm_num
      sum_eq_one := by change ∑ _ : PUnit, (1 : ℝ) = 1; simp
    }
  | n + 1 => (powProb ν n).prod ν

def powSum {G Ω₁ : Type u} [AddCommGroup G] (Z : Ω₁ → G) : ∀ n, PowSpace Ω₁ n → G
  | 0, _ => 0
  | n + 1, ω => powSum Z n ω.1 + Z ω.2

abbrev ConvSpace (Ω₁ : Type u) (i j : Nat) : Type u := PowSpace Ω₁ i × PowSpace Ω₁ j

noncomputable def convProb {Ω₁ : Type u} [Fintype Ω₁] (ν : FinProb Ω₁) (i j : Nat) :
    FinProb (ConvSpace Ω₁ i j) :=
  (powProb ν i).prod (powProb ν j)

def convSum {G Ω₁ : Type u} [AddCommGroup G] (X Y : Ω₁ → G) (i j : Nat)
    (ω : ConvSpace Ω₁ i j) : G :=
  powSum X i ω.1 + powSum Y j ω.2

noncomputable def hConv {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (i j : Nat) : ℝ :=
  H (convProb ν i j) (convSum X Y i j)

lemma convSum_add_X_law {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (i j : Nat) :
    SameLaw ((convProb ν i j).prod ν) (fun ω => convSum X Y i j ω.1 + X ω.2)
      (convProb ν (i + 1) j) (convSum X Y (i + 1) j) := by
  let e : (PowSpace Ω₁ i × PowSpace Ω₁ j) × Ω₁ ≃ (PowSpace Ω₁ i × Ω₁) × PowSpace Ω₁ j :=
    { toFun := fun ω => ((ω.1.1, ω.2), ω.1.2), invFun := fun p => ((p.1.1, p.2), p.1.2),
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  intro v; unfold mass
  refine Finset.sum_equiv e (fun ω => ?_) (fun ω _ => by
    show (powProb ν i).p ω.1.1 * (powProb ν j).p ω.1.2 * ν.p ω.2 =
      ((powProb ν i).p ω.1.1 * ν.p ω.2) * (powProb ν j).p ω.1.2; ring)
  have hadd : convSum X Y i j ω.1 + X ω.2 = convSum X Y (i + 1) j (e ω) := by
    show powSum X i ω.1.1 + powSum Y j ω.1.2 + X ω.2 =
      powSum X i ω.1.1 + X ω.2 + powSum Y j ω.1.2; abel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadd]; exact Iff.rfl

lemma convSum_add_Y_law {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (i j : Nat) :
    SameLaw ((convProb ν i j).prod ν) (fun ω => convSum X Y i j ω.1 + Y ω.2)
      (convProb ν i (j + 1)) (convSum X Y i (j + 1)) := by
  let e : (PowSpace Ω₁ i × PowSpace Ω₁ j) × Ω₁ ≃ PowSpace Ω₁ i × (PowSpace Ω₁ j × Ω₁) :=
    Equiv.prodAssoc _ _ _
  intro v; unfold mass
  refine Finset.sum_equiv e (fun ω => ?_) (fun ω _ => by
    show (powProb ν i).p ω.1.1 * (powProb ν j).p ω.1.2 * ν.p ω.2 =
      (powProb ν i).p ω.1.1 * ((powProb ν j).p ω.1.2 * ν.p ω.2); ring)
  have hadd : convSum X Y i j ω.1 + Y ω.2 = convSum X Y i (j + 1) (e ω) := by
    show powSum X i ω.1.1 + powSum Y j ω.1.2 + Y ω.2 =
      powSum X i ω.1.1 + (powSum Y j ω.1.2 + Y ω.2); abel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadd]; exact Iff.rfl

lemma hConv_add_X {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (i j : Nat) :
    H ((convProb ν i j).prod ν) (fun ω => convSum X Y i j ω.1 + X ω.2) = hConv ν X Y (i + 1) j :=
  H_eq_of_same_law (convSum_add_X_law ν X Y i j)

lemma hConv_add_Y {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (i j : Nat) :
    H ((convProb ν i j).prod ν) (fun ω => convSum X Y i j ω.1 + Y ω.2) = hConv ν X Y i (j + 1) :=
  H_eq_of_same_law (convSum_add_Y_law ν X Y i j)

lemma hConv_swap_XY {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) (i j : Nat) :
    hConv ν Y X i j = hConv ν X Y j i := by
  let e : PowSpace Ω₁ i × PowSpace Ω₁ j ≃ PowSpace Ω₁ j × PowSpace Ω₁ i := Equiv.prodComm _ _
  apply H_eq_of_same_law; intro v; unfold mass
  refine Finset.sum_equiv e (fun ω => ?_) (fun ω _ => by
    show (powProb ν i).p ω.1 * (powProb ν j).p ω.2 = (powProb ν j).p ω.2 * (powProb ν i).p ω.1; ring)
  have hadd : convSum Y X i j ω = convSum X Y j i (e ω) := by
    show powSum Y i ω.1 + powSum X j ω.2 = powSum X j ω.2 + powSum Y i ω.1; exact add_comm _ _
  simp [Finset.mem_filter, hadd]

lemma hConv_00 {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) : hConv ν X Y 0 0 = 0 := by
  have hc : convSum X Y 0 0 = fun _ => (0 : G) := funext fun _ => by simp [convSum, powSum]
  unfold hConv; rw [hc]; exact H_const _ _

lemma hConv_10 {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) : hConv ν X Y 1 0 = H ν X := by
  unfold hConv
  have h1 : SameLaw (convProb ν 1 0) (convSum X Y 1 0) (powProb ν 1) (powSum X 1) := by
    rw [show convSum X Y 1 0 = fun ω => powSum X 1 ω.1 from funext fun ω => by simp [convSum, powSum]]
    exact sameLaw_prod_fst (powProb ν 1) (powProb ν 0) (powSum X 1)
  have h2 : SameLaw (powProb ν 1) (powSum X 1) ν X := by
    rw [show powSum X 1 = fun ω => X ω.2 from funext fun ω => by simp [powSum]]
    exact sameLaw_prod_snd (powProb ν 0) ν X
  exact H_eq_of_same_law (fun v => (h1 v).trans (h2 v))

lemma hConv_01 {G Ω₁ : Type u} [AddCommGroup G] [Fintype Ω₁]
    (ν : FinProb Ω₁) (X Y : Ω₁ → G) : hConv ν X Y 0 1 = H ν Y := by
  rw [← hConv_swap_XY, hConv_10]

end CertChecker

end C3aGHR
