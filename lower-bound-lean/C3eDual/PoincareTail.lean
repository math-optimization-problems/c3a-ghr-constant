module

public import C3eDual.ZSumBound
public import C3eDual.DiffBuckets
public import C3eDual.FreimanLattice
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section

namespace C3eDual

open scoped Pointwise BigOperators


theorem kernel_basis_unique {A B L : ℕ} (hB : 0 < B) {u : Fin L → ℤ} {k1 k2 : ℕ → ℤ}
    (h10 : k1 0 = 0) (h20 : k2 0 = 0)
    (h1 : ∀ i : Fin L, u i = k1 i.val * (A : ℤ) - k1 (i.val + 1) * (B : ℤ))
    (h2 : ∀ i : Fin L, u i = k2 i.val * (A : ℤ) - k2 (i.val + 1) * (B : ℤ)) :
    ∀ j ≤ L, k1 j = k2 j := by
  intro j
  induction j with
  | zero => intro _; rw [h10, h20]
  | succ m ih =>
    intro hm
    have hmL : m < L := by omega
    have heq := ih (by omega)
    have hu1 := h1 ⟨m, hmL⟩
    have hu2 := h2 ⟨m, hmL⟩
    have hmul : (k1 (m + 1) - k2 (m + 1)) * (B : ℤ) = 0 := by
      have : k1 m * (A : ℤ) - k1 (m + 1) * (B : ℤ) = k2 m * (A : ℤ) - k2 (m + 1) * (B : ℤ) := by
        rw [← hu1, ← hu2]
      rw [heq] at this; linarith only [this]
    have hBne : (B : ℤ) ≠ 0 := by omega
    have hsub := (mul_eq_zero.mp hmul).resolve_right hBne
    omega

private theorem telescope_right {A B : ℤ} (k : ℕ → ℤ) (j m : ℕ) :
    ∑ i ∈ Finset.range m,
      A ^ (m - 1 - i) * B ^ i * (k (j + i) * A - k (j + i + 1) * B) =
        k j * A ^ m - k (j + m) * B ^ m := by
  have h := telescope_left (A := A) (B := B) (fun t => k (j + t)) m
  simpa only [add_zero, Nat.add_assoc] using h

private theorem geom_diff_sum_local (A B : ℤ) :
    ∀ n : ℕ, (B - A) * ∑ i ∈ Finset.range n, A ^ (n - 1 - i) * B ^ i = B ^ n - A ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hprev : ∑ i ∈ Finset.range m, A ^ (m - i) * B ^ i =
        A * ∑ i ∈ Finset.range m, A ^ (m - 1 - i) * B ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hexp : m - i = (m - 1 - i) + 1 := by omega
      rw [hexp, pow_succ']; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul] at hprev ⊢
    rw [hprev]
    calc (B - A) * (A * ∑ i ∈ Finset.range m, A ^ (m - 1 - i) * B ^ i) + (B - A) * B ^ m
        = A * ((B - A) * ∑ i ∈ Finset.range m, A ^ (m - 1 - i) * B ^ i) + (B - A) * B ^ m := by ring
      _ = A * (B ^ m - A ^ m) + (B - A) * B ^ m := by rw [ih]
      _ = B ^ (m + 1) - A ^ (m + 1) := by rw [pow_succ', pow_succ']; ring

theorem kernel_coord_bound_right {A B D : ℤ} {L : ℕ}
    (hA : 0 < A) (hAB : A < B)
    {k : ℕ → ℤ} (hkL : k L = 0)
    (hu : ∀ i : Fin L, |k i.val * A - k (i.val + 1) * B| ≤ D)
    {j : ℕ} (hj : j ≤ L) :
    A ^ (L - j) * (B - A) * |k j| ≤ D * (B ^ (L - j) - A ^ (L - j)) := by
  have hB : 0 < B := by linarith
  have htele := telescope_right (A := A) (B := B) k j (L - j)
  have hjL : j + (L - j) = L := by omega
  rw [hjL, hkL, zero_mul, sub_zero] at htele
  have habs : A ^ (L - j) * |k j| ≤ ∑ i ∈ Finset.range (L - j), A ^ (L - j - 1 - i) * B ^ i * D := by
    have h1 : A ^ (L - j) * |k j| = |k j * A ^ (L - j)| := by
      rw [abs_mul, abs_of_pos (pow_pos hA _)]; ring
    rw [h1, ← htele]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have him : i < L - j := Finset.mem_range.mp hi
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hA _), abs_of_pos (pow_pos hB _)]
    have hcoeff : 0 ≤ A ^ (L - j - 1 - i) * B ^ i := mul_nonneg (pow_nonneg hA.le _) (pow_nonneg hB.le _)
    exact mul_le_mul_of_nonneg_left (hu ⟨j + i, by omega⟩) hcoeff
  have hmul : (B - A) * (A ^ (L - j) * |k j|) ≤
      (B - A) * ∑ i ∈ Finset.range (L - j), A ^ (L - j - 1 - i) * B ^ i * D :=
    mul_le_mul_of_nonneg_left habs (by linarith)
  have hrhs : (B - A) * ∑ i ∈ Finset.range (L - j), A ^ (L - j - 1 - i) * B ^ i * D =
      D * (B ^ (L - j) - A ^ (L - j)) := by
    rw [← Finset.sum_mul]
    calc (B - A) * ((∑ i ∈ Finset.range (L - j), A ^ (L - j - 1 - i) * B ^ i) * D)
        = D * ((B - A) * ∑ i ∈ Finset.range (L - j), A ^ (L - j - 1 - i) * B ^ i) := by ring
      _ = D * (B ^ (L - j) - A ^ (L - j)) := by rw [geom_diff_sum_local A B (L - j)]
  linarith only [hmul, hrhs]

private theorem kernel_left_num_check :
    (71500 : ℤ) * ((14184 : ℤ) ^ 33 - (14149 : ℤ) ^ 33) < 163 * 35 * (14184 : ℤ) ^ 33 := by decide +kernel

private theorem kernel_right_num_check :
    (71500 : ℤ) * ((14184 : ℤ) ^ 30 - (14149 : ℤ) ^ 30) < 163 * 35 * (14149 : ℤ) ^ 30 := by decide +kernel

theorem c3e_kernel_coord_le_162 {k : ℕ → ℤ}
    (hk0 : k 0 = 0) (hkL : k paramL = 0)
    (hu : ∀ i : Fin paramL, |k i.val * (paramA : ℤ) - k (i.val + 1) * (paramB : ℤ)| ≤ 71500) :
    ∀ j ≤ paramL, |k j| ≤ 162 := by
  intro j hj
  have hApos : (0 : ℤ) < (paramA : ℤ) := by rw [paramA_def]; decide
  have hAB : (paramA : ℤ) < (paramB : ℤ) := by rw [paramA_def, paramB_def]; decide
  have hBpos : (0 : ℤ) < (paramB : ℤ) := by linarith
  by_cases hj33 : j ≤ 33
  · have hleft := kernel_coord_bound_left hApos hAB hk0 hu hj
    have hmono : (paramB : ℤ) ^ 33 * ((paramB : ℤ) ^ j - (paramA : ℤ) ^ j) ≤
        (paramB : ℤ) ^ j * ((paramB : ℤ) ^ 33 - (paramA : ℤ) ^ 33) := by
      have h1 : (paramA : ℤ) ^ 33 ≤ (paramA : ℤ) ^ j * (paramB : ℤ) ^ (33 - j) := by
        have hsplit : (paramA : ℤ) ^ 33 = (paramA : ℤ) ^ j * (paramA : ℤ) ^ (33 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj33]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hApos.le hAB.le _) (pow_nonneg hApos.le _)
      have hBsplit : (paramB : ℤ) ^ 33 = (paramB : ℤ) ^ j * (paramB : ℤ) ^ (33 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj33]
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hBpos.le j)
      have heq1 : (paramB : ℤ) ^ 33 * ((paramB : ℤ) ^ j - (paramA : ℤ) ^ j) =
          (paramB : ℤ) ^ j * (paramB : ℤ) ^ 33 - (paramB : ℤ) ^ j * ((paramA : ℤ) ^ j * (paramB : ℤ) ^ (33 - j)) := by
        rw [hBsplit]; ring
      have heq2 : (paramB : ℤ) ^ j * ((paramB : ℤ) ^ 33 - (paramA : ℤ) ^ 33) =
          (paramB : ℤ) ^ j * (paramB : ℤ) ^ 33 - (paramB : ℤ) ^ j * (paramA : ℤ) ^ 33 := by ring
      linarith only [heq1, heq2, h2]
    have hmul : (paramB : ℤ) ^ j * ((paramB : ℤ) ^ 33 * ((paramB : ℤ) - (paramA : ℤ)) * |k j|) ≤
        (paramB : ℤ) ^ j * (71500 * ((paramB : ℤ) ^ 33 - (paramA : ℤ) ^ 33)) := by
      have h1 := mul_le_mul_of_nonneg_left hleft (pow_nonneg hBpos.le 33)
      have h2 := mul_le_mul_of_nonneg_left hmono (by omega : (0 : ℤ) ≤ 71500)
      nlinarith only [h1, h2]
    have h33 : (paramB : ℤ) ^ 33 * ((paramB : ℤ) - (paramA : ℤ)) * |k j| ≤
        71500 * ((paramB : ℤ) ^ 33 - (paramA : ℤ) ^ 33) :=
      le_of_mul_le_mul_left hmul (pow_pos hBpos j)
    rw [paramA_def, paramB_def] at h33; push_cast at h33
    have hnum := kernel_left_num_check
    have hlt : |k j| < 163 := by
      by_contra hge
      push Not at hge
      have : (14184 : ℤ) ^ 33 * (14184 - 14149) * 163 ≤ (14184 : ℤ) ^ 33 * (14184 - 14149) * |k j| :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      linarith only [this, h33, hnum]
    omega
  · have hm30 : paramL - j ≤ 30 := by rw [paramL_def] at hj ⊢; omega
    have hright := kernel_coord_bound_right hApos hAB hkL hu hj
    set m := paramL - j
    have hmono : (paramA : ℤ) ^ 30 * ((paramB : ℤ) ^ m - (paramA : ℤ) ^ m) ≤
        (paramA : ℤ) ^ m * ((paramB : ℤ) ^ 30 - (paramA : ℤ) ^ 30) := by
      have h1 : (paramA : ℤ) ^ (30 - m) * (paramB : ℤ) ^ m ≤ (paramB : ℤ) ^ 30 := by
        have hsplit : (paramB : ℤ) ^ 30 = (paramB : ℤ) ^ (30 - m) * (paramB : ℤ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm30]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hApos.le hAB.le _) (pow_nonneg hBpos.le _)
      have hAsplit : (paramA : ℤ) ^ 30 = (paramA : ℤ) ^ m * (paramA : ℤ) ^ (30 - m) := by
        rw [← pow_add, Nat.add_sub_of_le hm30]
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hApos.le m)
      have heq1 : (paramA : ℤ) ^ 30 * ((paramB : ℤ) ^ m - (paramA : ℤ) ^ m) =
          (paramA : ℤ) ^ m * ((paramA : ℤ) ^ (30 - m) * (paramB : ℤ) ^ m) - (paramA : ℤ) ^ m * (paramA : ℤ) ^ 30 := by
        rw [hAsplit]; ring
      have heq2 : (paramA : ℤ) ^ m * ((paramB : ℤ) ^ 30 - (paramA : ℤ) ^ 30) =
          (paramA : ℤ) ^ m * (paramB : ℤ) ^ 30 - (paramA : ℤ) ^ m * (paramA : ℤ) ^ 30 := by ring
      linarith only [heq1, heq2, h2]
    have hmul : (paramA : ℤ) ^ m * ((paramA : ℤ) ^ 30 * ((paramB : ℤ) - (paramA : ℤ)) * |k j|) ≤
        (paramA : ℤ) ^ m * (71500 * ((paramB : ℤ) ^ 30 - (paramA : ℤ) ^ 30)) := by
      have h1 := mul_le_mul_of_nonneg_left hright (pow_nonneg hApos.le 30)
      have h2 := mul_le_mul_of_nonneg_left hmono (by omega : (0 : ℤ) ≤ 71500)
      nlinarith only [h1, h2]
    have h30 : (paramA : ℤ) ^ 30 * ((paramB : ℤ) - (paramA : ℤ)) * |k j| ≤
        71500 * ((paramB : ℤ) ^ 30 - (paramA : ℤ) ^ 30) :=
      le_of_mul_le_mul_left hmul (pow_pos hApos m)
    rw [paramA_def, paramB_def] at h30; push_cast at h30
    have hnum := kernel_right_num_check
    have hlt : |k j| < 163 := by
      by_contra hge
      push Not at hge
      have : (14149 : ℤ) ^ 30 * (14184 - 14149) * 163 ≤ (14149 : ℤ) ^ 30 * (14184 - 14149) * |k j| :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      linarith only [this, h30, hnum]
    omega


def kernelStep (k : ℕ → ℤ) (i : Fin paramL) : ℤ := k (i.val + 1) - k i.val

theorem kernelStep_def (k : ℕ → ℤ) (i : Fin paramL) :
    kernelStep k i = k (i.val + 1) - k i.val := by rfl

def kernelTV (k : ℕ → ℤ) : ℕ := ∑ i : Fin paramL, (kernelStep k i).natAbs

theorem kernelTV_def (k : ℕ → ℤ) :
    kernelTV k = ∑ i : Fin paramL, (kernelStep k i).natAbs := by rfl

theorem kernel_eq_sum_steps {L : ℕ} (k : ℕ → ℤ) (hk0 : k 0 = 0) :
    ∀ j ≤ L, k j = ∑ i ∈ Finset.range j, (k (i + 1) - k i) := by
  intro j hj
  induction j with
  | zero => simp [hk0]
  | succ m ih => rw [Finset.sum_range_succ, ← ih (by omega)]; ring

theorem sum_kernelStep_eq_zero {k : ℕ → ℤ} (hk0 : k 0 = 0) (hkL : k paramL = 0) :
    ∑ i : Fin paramL, kernelStep k i = 0 := by
  have h1 : ∑ i : Fin paramL, kernelStep k i = ∑ i ∈ Finset.range paramL, (k (i + 1) - k i) := by
    refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
      (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [h1, ← kernel_eq_sum_steps (L := paramL) k hk0 paramL le_rfl, hkL]

theorem kernelTV_even {k : ℕ → ℤ} (hk0 : k 0 = 0) (hkL : k paramL = 0) :
    2 ∣ kernelTV k := by
  have hsum0 := sum_kernelStep_eq_zero hk0 hkL
  have hmod : ∀ s : Finset (Fin paramL),
      (∑ i ∈ s, ((kernelStep k i).natAbs : ℤ)) ≡ ∑ i ∈ s, kernelStep k i [ZMOD 2] := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_mod : ((kernelStep k a).natAbs : ℤ) ≡ kernelStep k a [ZMOD 2] := by
        change ((kernelStep k a).natAbs : ℤ) % 2 = kernelStep k a % 2
        omega
      exact ha_mod.add ih
  have h0 := hmod Finset.univ
  rw [hsum0] at h0
  change ((∑ i : Fin paramL, ((kernelStep k i).natAbs : ℤ)) % 2) = 0 % 2 at h0
  have hcast : (kernelTV k : ℤ) = ∑ i : Fin paramL, ((kernelStep k i).natAbs : ℤ) := by
    dsimp only [kernelTV]; push_cast; rfl
  rw [← hcast] at h0
  omega

theorem two_mul_abs_le_kernelTV {k : ℕ → ℤ} (hk0 : k 0 = 0) (hkL : k paramL = 0)
    {j : ℕ} (hj : j ≤ paramL) :
    2 * (k j).natAbs ≤ kernelTV k := by
  have hleft : (k j).natAbs ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => i.val < j), (kernelStep k i).natAbs := by
    have hsum : k j = ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => i.val < j), kernelStep k i := by
      rw [kernel_eq_sum_steps (L := paramL) k hk0 j hj]
      refine Finset.sum_bij (fun m hm => ⟨m, by have := Finset.mem_range.mp hm; omega⟩)
        (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun i hi => ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have habs : |k j| ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => i.val < j), |kernelStep k i| := by
      rw [hsum]; exact Finset.abs_sum_le_sum_abs _ _
    have hc : ((k j).natAbs : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => i.val < j), ((kernelStep k i).natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs] using habs
    exact_mod_cast hc
  have hright : (k j).natAbs ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => ¬ i.val < j), (kernelStep k i).natAbs := by
    have htot := sum_kernelStep_eq_zero hk0 hkL
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin paramL))
      (fun i : Fin paramL => i.val < j) (fun i => kernelStep k i)
    have hsumL : k j = ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => i.val < j), kernelStep k i := by
      rw [kernel_eq_sum_steps (L := paramL) k hk0 j hj]
      refine Finset.sum_bij (fun m hm => ⟨m, by have := Finset.mem_range.mp hm; omega⟩)
        (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun i hi => ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hsumR : -k j = ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => ¬ i.val < j), kernelStep k i := by
      linarith only [htot, hpart, hsumL]
    have habs : |k j| ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => ¬ i.val < j), |kernelStep k i| := by
      rw [← abs_neg, hsumR]; exact Finset.abs_sum_le_sum_abs _ _
    have hc : ((k j).natAbs : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin paramL => ¬ i.val < j), ((kernelStep k i).natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs] using habs
    exact_mod_cast hc
  have htv : (∑ i ∈ Finset.univ.filter (fun i : Fin paramL => i.val < j), (kernelStep k i).natAbs) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin paramL => ¬ i.val < j), (kernelStep k i).natAbs) = kernelTV k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  omega

theorem card_nat_tuples_sum_eq (L m : ℕ) :
    ((Fintype.piFinset fun _ : Fin (L + 1) => Finset.range (m + 1)).filter
      fun p : Fin (L + 1) → ℕ => ∑ i : Fin (L + 1), p i = m).card = Nat.choose (L + m) m := by
  induction L generalizing m with
  | zero =>
    have heq : ((Fintype.piFinset fun _ : Fin 1 => Finset.range (m + 1)).filter
        fun p : Fin 1 → ℕ => ∑ i : Fin 1, p i = m) = {fun _ => m} := by
      ext p
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, h0⟩; funext i; rw [Fin.eq_zero i]; exact h0
      · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self m, rfl⟩
    rw [heq, Finset.card_singleton, zero_add, Nat.choose_self]
  | succ r ih =>
    induction m with
    | zero =>
      have heq : ((Fintype.piFinset fun _ : Fin (r + 2) => Finset.range 1).filter
          fun p : Fin (r + 2) → ℕ => ∑ i : Fin (r + 2), p i = 0) = {fun _ => 0} := by
        ext p
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _⟩; funext i; have := h1 i; omega
        · rintro rfl; exact ⟨fun _ => Nat.zero_lt_one, by simp⟩
      rw [heq, Finset.card_singleton, add_zero, Nat.choose_zero_right]
    | succ k ihm =>
      let S := (Fintype.piFinset fun _ : Fin (r + 2) => Finset.range (k + 2)).filter
        fun p : Fin (r + 2) → ℕ => ∑ i : Fin (r + 2), p i = k + 1
      let S0 := S.filter fun p => p 0 = 0
      let S1 := S.filter fun p => p 0 ≠ 0
      have hsplit : S.card = S0.card + S1.card := by
        have hd : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hu : S0 ∪ S1 = S := by
          ext p; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← hu, Finset.card_union_of_disjoint hd]
      have hS0 : S0.card = Nat.choose (r + (k + 1)) (k + 1) := by
        rw [← ih (k + 1)]
        refine Finset.card_bij (fun p _ => fun j : Fin (r + 1) => p j.succ) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hp0⟩
          rcases Finset.mem_filter.mp hpS with ⟨hpi, hsum⟩
          rw [Fin.sum_univ_succ, hp0, zero_add] at hsum
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hpi j.succ, hsum⟩
        · intro p1 hp1 p2 hp2 heq
          have h10 := (Finset.mem_filter.mp hp1).2
          have h20 := (Finset.mem_filter.mp hp2).2
          funext i; refine Fin.cases (by rw [h10, h20]) (fun j => congrFun heq j) i
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hpi, hsum⟩
          refine ⟨Fin.cons 0 q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩, funext fun j => rfl⟩
          · exact Fintype.mem_piFinset.mpr fun i => Fin.cases (Finset.mem_range.mpr (Nat.zero_lt_succ _))
              (fun j => Fintype.mem_piFinset.mp hpi j) i
          · rw [Fin.sum_univ_succ]; simpa using hsum
      have hS1 : S1.card = Nat.choose ((r + 1) + k) k := by
        rw [← ihm]
        refine Finset.card_bij (fun p _ => fun i : Fin (r + 2) => if i = 0 then p 0 - 1 else p i) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hp0⟩
          rcases Finset.mem_filter.mp hpS with ⟨hpi, hsum⟩
          have hsum' : (∑ i : Fin (r + 2), if i = 0 then p 0 - 1 else p i) = k := by
            rw [Fin.sum_univ_succ] at hsum ⊢
            simp only [ite_true, Fin.succ_ne_zero, ite_false]
            omega
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsum'⟩
          rw [Finset.mem_range]
          have hle : (if i = 0 then p 0 - 1 else p i) ≤ ∑ j : Fin (r + 2), if j = 0 then p 0 - 1 else p j :=
            Finset.single_le_sum (f := fun j : Fin (r + 2) => if j = 0 then p 0 - 1 else p j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · intro p1 hp1 p2 hp2 heq
          have h10 := (Finset.mem_filter.mp hp1).2
          have h20 := (Finset.mem_filter.mp hp2).2
          funext i
          by_cases hi : i = 0
          · subst hi; have h0 := congrFun heq 0; simp only [ite_true] at h0; omega
          · have hi' := congrFun heq i; simp only [hi, ite_false] at hi'; exact hi'
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hpi, hsum⟩
          let p : Fin (r + 2) → ℕ := fun i => if i = 0 then q 0 + 1 else q i
          refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp [p]⟩, ?_⟩
          · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
            have hqi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hpi i)
            dsimp only [p]; split_ifs with hi
            · subst hi; omega
            · omega
          · rw [Fin.sum_univ_succ] at hsum ⊢
            simp only [p, ite_true, Fin.succ_ne_zero, ite_false]; omega
          · funext i
            by_cases hi : i = 0
            · subst hi; simp [p]
            · simp [p, hi]
      rw [hsplit, hS0, hS1]
      have hch : Nat.choose ((r + 1) + (k + 1)) (k + 1) =
          Nat.choose ((r + 1) + k) k + Nat.choose ((r + 1) + k) (k + 1) := by
        have hrew : (r + 1) + (k + 1) = ((r + 1) + k) + 1 := by omega
        rw [hrew, Nat.choose_succ_succ]
      have hrew2 : r + (k + 1) = (r + 1) + k := by omega
      rw [hrew2]; omega

theorem card_balanced_steps_le (L m M : ℕ) :
    ((Fintype.piFinset fun _ : Fin (L + 1) => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
      fun d : Fin (L + 1) → ℤ => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m)).card ≤
      (Nat.choose (L + m) m) ^ 2 := by
  let P := (Fintype.piFinset fun _ : Fin (L + 1) => Finset.range (m + 1)).filter
    fun p : Fin (L + 1) → ℕ => ∑ i : Fin (L + 1), p i = m
  let toPair : (Fin (L + 1) → ℤ) → (Fin (L + 1) → ℕ) × (Fin (L + 1) → ℕ) :=
    fun d => (fun i => (d i).toNat, fun i => (-d i).toNat)
  have hinj : Set.InjOn toPair
      (((Fintype.piFinset fun _ : Fin (L + 1) => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
        fun d => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m) : Finset _) : Set _) := by
    intro d1 _ d2 _ heq
    have hp := congrArg Prod.fst heq
    have hm := congrArg Prod.snd heq
    funext i
    have h1 := congrFun hp i
    have h2 := congrFun hm i
    dsimp only [toPair] at h1 h2
    omega
  have hmaps : ∀ d ∈ (Fintype.piFinset fun _ : Fin (L + 1) => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
      (fun d => (∑ i, d i = 0) ∧ (∑ i, (d i).natAbs = 2 * m)), toPair d ∈ P ×ˢ P := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨hsum0, htv⟩
    have hpos_neg_sum : (∑ i : Fin (L + 1), ((d i).toNat : ℤ)) - (∑ i : Fin (L + 1), ((-d i).toNat : ℤ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ i : Fin (L + 1), ((d i).toNat : ℤ) - ((-d i).toNat : ℤ) = d i := fun i => by omega
      simp_rw [hpt]; exact hsum0
    have hpos_neg_add : (∑ i : Fin (L + 1), (d i).toNat) + (∑ i : Fin (L + 1), (-d i).toNat) = 2 * m := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i : Fin (L + 1), (d i).toNat + (-d i).toNat = (d i).natAbs := fun i => by omega
      simp_rw [hpt]; exact htv
    have hpos_neg_add_z : (∑ i : Fin (L + 1), ((d i).toNat : ℤ)) + (∑ i : Fin (L + 1), ((-d i).toNat : ℤ)) = 2 * (m : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) hpos_neg_add
      push_cast at this; exact this
    have hsp_z : (∑ i : Fin (L + 1), ((d i).toNat : ℤ)) = (m : ℤ) := by omega
    have hsp : ∑ i : Fin (L + 1), (d i).toNat = m := by
      have : ((∑ i : Fin (L + 1), (d i).toNat : ℕ) : ℤ) = (m : ℤ) := by push_cast; exact hsp_z
      exact_mod_cast this
    have hsn : ∑ i : Fin (L + 1), (-d i).toNat = m := by omega
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsp⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsn⟩⟩
    · dsimp only [toPair]; rw [Finset.mem_range]
      have hle : (d i).toNat ≤ ∑ j : Fin (L + 1), (d j).toNat :=
        Finset.single_le_sum (f := fun j => (d j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · dsimp only [toPair]; rw [Finset.mem_range]
      have hle : (-d i).toNat ≤ ∑ j : Fin (L + 1), (-d j).toNat :=
        Finset.single_le_sum (f := fun j => (-d j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  calc _ ≤ (P ×ˢ P).card := Finset.card_le_card_of_injOn toPair (fun d hd => hmaps d hd) hinj
    _ = P.card * P.card := Finset.card_product P P
    _ = (Nat.choose (L + m) m) ^ 2 := by rw [card_nat_tuples_sum_eq L m, sq]

theorem chernoff_l1_tail {L M V0 : ℕ} {ρ u : ℝ} (hρ : 0 < ρ) (hρu : ρ ≤ u) (hu1 : u < 1) :
    ∑ d ∈ (Fintype.piFinset fun _ : Fin L => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
        (fun d => V0 ≤ ∑ i : Fin L, (d i).natAbs),
      ρ ^ (∑ i : Fin L, (d i).natAbs) ≤
    (ρ / u) ^ V0 * ((1 + u) / (1 - u)) ^ L := by
  have hu0 : 0 < u := lt_of_lt_of_le hρ hρu
  have h1mu : 0 < 1 - u := by linarith
  have hru_le1 : ρ / u ≤ 1 := (div_le_one hu0).mpr hρu
  let Dall := Fintype.piFinset fun _ : Fin L => Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hpt : ∀ d ∈ Dall.filter (fun d => V0 ≤ ∑ i : Fin L, (d i).natAbs),
      ρ ^ (∑ i : Fin L, (d i).natAbs) ≤ (ρ / u) ^ V0 * ∏ i : Fin L, u ^ (d i).natAbs := by
    intro d hd
    have hV : V0 ≤ ∑ i : Fin L, (d i).natAbs := (Finset.mem_filter.mp hd).2
    have hprod : ∏ i : Fin L, u ^ (d i).natAbs = u ^ (∑ i : Fin L, (d i).natAbs) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    have hpow_le : (ρ / u) ^ (∑ i : Fin L, (d i).natAbs) ≤ (ρ / u) ^ V0 :=
      pow_le_pow_of_le_one (div_nonneg hρ.le hu0.le) hru_le1 hV
    have hmul := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hu0.le (∑ i : Fin L, (d i).natAbs))
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hu0.ne')] at hmul
    exact hmul
  have h1D : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u ^ m.natAbs ≤ (1 + u) / (1 - u) := by
    let P := Finset.Icc (1 : ℤ) (M : ℤ)
    let N := Finset.Icc (-(M : ℤ)) (-1 : ℤ)
    have hsplit : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u ^ m.natAbs =
        1 + (∑ m ∈ P, u ^ m.natAbs) + (∑ m ∈ N, u ^ m.natAbs) := by
      have hd1 : Disjoint ({0} : Finset ℤ) P := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_singleton, P, Finset.mem_Icc] at h1 h2; omega
      have hd2 : Disjoint (({0} : Finset ℤ) ∪ P) N := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_union, Finset.mem_singleton, P, N, Finset.mem_Icc] at h1 h2; omega
      have hu_eq : ({0} : Finset ℤ) ∪ P ∪ N = Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, P, N, Finset.mem_Icc]; omega
      rw [← hu_eq, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      simp
    have hNP : ∑ m ∈ N, u ^ m.natAbs = ∑ m ∈ P, u ^ m.natAbs := by
      refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [N, P, Finset.mem_Icc] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro m hm; exact ⟨-m, by simp only [N, P, Finset.mem_Icc] at hm ⊢; omega, by omega⟩
      · intro m _; exact congrArg (u ^ ·) (Int.natAbs_neg m).symm
    have hP_le : ∑ m ∈ P, u ^ m.natAbs ≤ u / (1 - u) := by
      have hbij : ∑ m ∈ P, u ^ m.natAbs = u * ∑ j ∈ Finset.range M, u ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => (m - 1).toNat) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
        · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨(j : ℤ) + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro m hm; rw [Finset.mem_Icc] at hm
          rw [← pow_succ']; exact congrArg (u ^ ·) (by omega)
      rw [hbij, le_div_iff₀ h1mu]
      have hgeom : (u - 1) * ∑ j ∈ Finset.range M, u ^ j = u ^ M - 1 := mul_geom_sum u M
      have hpow : 0 ≤ u ^ M := pow_nonneg hu0.le M
      nlinarith only [hgeom, hpow, hu0]
    rw [hsplit, hNP]
    have hrew : 1 + u / (1 - u) + u / (1 - u) = (1 + u) / (1 - u) := by field_simp [h1mu.ne']; ring
    linarith only [hP_le, hrew]
  calc ∑ d ∈ Dall.filter (fun d => V0 ≤ ∑ i : Fin L, (d i).natAbs), ρ ^ (∑ i : Fin L, (d i).natAbs)
      ≤ ∑ d ∈ Dall.filter (fun d => V0 ≤ ∑ i : Fin L, (d i).natAbs),
          (ρ / u) ^ V0 * ∏ i : Fin L, u ^ (d i).natAbs := Finset.sum_le_sum hpt
    _ = (ρ / u) ^ V0 * ∑ d ∈ Dall.filter (fun d => V0 ≤ ∑ i : Fin L, (d i).natAbs),
          ∏ i : Fin L, u ^ (d i).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ (ρ / u) ^ V0 * ∑ d ∈ Dall, ∏ i : Fin L, u ^ (d i).natAbs := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg hρ.le hu0.le) V0)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => pow_nonneg hu0.le _
    _ = (ρ / u) ^ V0 * (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u ^ m.natAbs) ^ L := by
        rw [(Finset.prod_univ_sum (fun _ : Fin L => Finset.Icc (-(M : ℤ)) (M : ℤ))
              (fun _ m => u ^ m.natAbs)).symm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (ρ / u) ^ V0 * ((1 + u) / (1 - u)) ^ L := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg hρ.le hu0.le) V0)
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg hu0.le _) h1D L


noncomputable def F1 (βD : ℝ) (s : ℤ) : ℝ :=
  ∑ d ∈ (M1 - M1).filter (fun d => d + s ∈ M1 - M1),
    Real.exp (-(βD / 2) * ((cD1Nat d : ℝ) + (cD1Nat (d + s) : ℝ)))

theorem F1_def (βD : ℝ) (s : ℤ) :
    F1 βD s = ∑ d ∈ (M1 - M1).filter (fun d => d + s ∈ M1 - M1),
      Real.exp (-(βD / 2) * ((cD1Nat d : ℝ) + (cD1Nat (d + s) : ℝ))) := by rfl

theorem F1_nonneg (βD : ℝ) (s : ℤ) : 0 ≤ F1 βD s :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem F1_neg (βD : ℝ) (s : ℤ) : F1 βD (-s) = F1 βD s := by
  rw [F1_def, F1_def]
  refine Finset.sum_bij (fun d _ => d - s) ?_ ?_ ?_ ?_
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have : d + (-s) = d - s := by ring
      rwa [← this]
    · have : d - s + s = d := by ring
      rwa [this]
  · intro d1 _ d2 _ h; omega
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨h1, h2⟩
    refine ⟨d + s, Finset.mem_filter.mpr ⟨h2, ?_⟩, by ring⟩
    have : d + s + (-s) = d := by ring
    rwa [this]
  · intro d _
    have h1 : d - s + s = d := by ring
    have h2 : d + (-s) = d - s := by ring
    rw [h1, h2]; congr 1; ring

theorem F1_le_ZD1 (βD : ℝ) (s : ℤ) : F1 βD s ≤ ZD1 βD := by
  rw [F1_def, ZD1_def]
  have ham : ∀ d ∈ (M1 - M1).filter (fun d => d + s ∈ M1 - M1),
      Real.exp (-(βD / 2) * ((cD1Nat d : ℝ) + (cD1Nat (d + s) : ℝ))) ≤
        (1 / 2 : ℝ) * Real.exp (-βD * (cD1Nat d : ℝ)) +
        (1 / 2 : ℝ) * Real.exp (-βD * (cD1Nat (d + s) : ℝ)) := by
    intro d _
    let u := Real.exp (-(βD / 2) * (cD1Nat d : ℝ))
    let v := Real.exp (-(βD / 2) * (cD1Nat (d + s) : ℝ))
    have huv : Real.exp (-(βD / 2) * ((cD1Nat d : ℝ) + (cD1Nat (d + s) : ℝ))) = u * v := by
      dsimp only [u, v]; rw [← Real.exp_add]; congr 1; ring
    have hu2 : Real.exp (-βD * (cD1Nat d : ℝ)) = u * u := by
      dsimp only [u]; rw [← Real.exp_add]; congr 1; ring
    have hv2 : Real.exp (-βD * (cD1Nat (d + s) : ℝ)) = v * v := by
      dsimp only [v]; rw [← Real.exp_add]; congr 1; ring
    rw [huv, hu2, hv2]
    nlinarith only [sq_nonneg (u - v)]
  have hle := Finset.sum_le_sum ham
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  have hs1 : ∑ d ∈ (M1 - M1).filter (fun d => d + s ∈ M1 - M1), Real.exp (-βD * (cD1Nat d : ℝ)) ≤
      ∑ d ∈ M1 - M1, Real.exp (-βD * (cD1Nat d : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have hs2 : ∑ d ∈ (M1 - M1).filter (fun d => d + s ∈ M1 - M1), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) ≤
      ∑ d ∈ M1 - M1, Real.exp (-βD * (cD1Nat d : ℝ)) := by
    have himg : ∑ d ∈ (M1 - M1).filter (fun d => d + s ∈ M1 - M1), Real.exp (-βD * (cD1Nat (d + s) : ℝ)) =
        ∑ d ∈ ((M1 - M1).filter (fun d => d + s ∈ M1 - M1)).image (· + s), Real.exp (-βD * (cD1Nat d : ℝ)) :=
      (Finset.sum_image (f := fun d : ℤ => Real.exp (-βD * (cD1Nat d : ℝ))) (fun _ _ _ _ h => by omega)).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    exact (Finset.mem_filter.mp hd).2
  linarith only [hle, hs1, hs2]

theorem sum_1D_abs_le {sq : ℝ} (hsq0 : 0 < sq) (hsq1 : sq < 1) (d : ℤ) (U : ℕ) :
    ∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), sq ^ (a.natAbs + (a + d).natAbs) ≤
      ((d.natAbs : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2)) * sq ^ d.natAbs := by
  suffices hpos : ∀ (m : ℕ), ∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) ≤
      ((m : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2)) * sq ^ m by
    rcases Int.natAbs_eq d with h | h
    · rw [h]; exact hpos d.natAbs
    · have hbij : ∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), sq ^ (a.natAbs + (a + d).natAbs) =
          ∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), sq ^ (a.natAbs + (a + (d.natAbs : ℤ)).natAbs) := by
        refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
        · intro a _ b _ h; omega
        · intro a ha; exact ⟨-a, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at ha; omega), by omega⟩
        · intro a _
          refine congrArg (sq ^ ·) ?_
          have h1 : (-a).natAbs = a.natAbs := Int.natAbs_neg a
          have h2 : (-a + (d.natAbs : ℤ)).natAbs = (a + d).natAbs := by
            have : -a + (d.natAbs : ℤ) = -(a + d) := by omega
            rw [this, Int.natAbs_neg]
          rw [h1, h2]
      rw [hbij]; exact hpos d.natAbs
  intro m
  have h1msq2 : 0 < 1 - sq ^ 2 := by nlinarith only [hsq0, hsq1]
  let Iall := Finset.Icc (-(U : ℤ)) (U : ℤ)
  let Imid := Iall.filter fun a => -(m : ℤ) ≤ a ∧ a ≤ 0
  let Ipos := Iall.filter fun a => 0 < a
  let Ineg := Iall.filter fun a => a < -(m : ℤ)
  have hsplit : ∑ a ∈ Iall, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) =
      (∑ a ∈ Imid, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs)) +
      (∑ a ∈ Ipos, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs)) +
      (∑ a ∈ Ineg, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs)) := by
    have hd1 : Disjoint Imid Ipos := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [Imid, Ipos, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (Imid ∪ Ipos) Ineg := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Imid, Ipos, Ineg, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hu : Imid ∪ Ipos ∪ Ineg = Iall := by
      ext a; simp only [Imid, Ipos, Ineg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : 0 < a
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · by_cases h2 : -(m : ℤ) ≤ a
          · exact Or.inl (Or.inl ⟨h, h2, by omega⟩)
          · exact Or.inr ⟨h, by omega⟩
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
  have hmid : ∑ a ∈ Imid, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) ≤ ((m : ℝ) + 1) * sq ^ m := by
    have hconst : ∀ a ∈ Imid, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) = sq ^ m := fun a ha => by
      have := (Finset.mem_filter.mp ha).2; exact congrArg (sq ^ ·) (by omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : Imid.card ≤ m + 1 := by
      have hsub : Imid ⊆ Finset.Icc (-(m : ℤ)) 0 := fun a ha => Finset.mem_Icc.mpr (Finset.mem_filter.mp ha).2
      have hle := Finset.card_le_card hsub
      rw [Int.card_Icc] at hle
      omega
    have hcr : (Imid.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcr (pow_nonneg hsq0.le m)
  have hpos_le : ∑ a ∈ Ipos, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) ≤ (sq ^ 2 / (1 - sq ^ 2)) * sq ^ m := by
    have hbij : ∑ a ∈ Ipos, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) ≤
        sq ^ m * (sq ^ 2 * ∑ j ∈ Finset.range U, (sq ^ 2) ^ j) := by
      have hterm : ∀ a ∈ Ipos, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) =
          sq ^ m * (sq ^ 2 * (sq ^ 2) ^ (a - 1).toNat) := fun a ha => by
        have hgt := (Finset.mem_filter.mp ha).2
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact congrArg (sq ^ ·) (by omega)
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hsq0.le 2)) (pow_nonneg hsq0.le m)
      have himg : ∑ a ∈ Ipos, (sq ^ 2) ^ (a - 1).toNat =
          ∑ j ∈ Ipos.image (fun a => (a - 1).toNat), (sq ^ 2) ^ j :=
        (Finset.sum_image (f := fun j : ℕ => (sq ^ 2) ^ j) (fun a ha b hb h => by
          have ha1 := (Finset.mem_filter.mp ha).2; have hb1 := (Finset.mem_filter.mp hb).2; omega)).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (pow_nonneg hsq0.le 2) _)
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haI, ha0⟩
      rw [Finset.mem_Icc] at haI; rw [Finset.mem_range]; omega
    have hgeom : sq ^ 2 * ∑ j ∈ Finset.range U, (sq ^ 2) ^ j ≤ sq ^ 2 / (1 - sq ^ 2) := by
      rw [le_div_iff₀ h1msq2]
      have hg := mul_geom_sum (sq ^ 2) U
      have hp : 0 ≤ (sq ^ 2) ^ U := pow_nonneg (pow_nonneg hsq0.le 2) U
      nlinarith only [hg, hp, hsq0]
    have hmul := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hsq0.le m)
    linarith only [hbij, hmul]
  have hneg_le : ∑ a ∈ Ineg, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) ≤ (sq ^ 2 / (1 - sq ^ 2)) * sq ^ m := by
    have hbij : ∑ a ∈ Ineg, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) ≤
        sq ^ m * (sq ^ 2 * ∑ j ∈ Finset.range U, (sq ^ 2) ^ j) := by
      have hterm : ∀ a ∈ Ineg, sq ^ (a.natAbs + (a + (m : ℤ)).natAbs) =
          sq ^ m * (sq ^ 2 * (sq ^ 2) ^ (-(m : ℤ) - a - 1).toNat) := fun a ha => by
        have hlt := (Finset.mem_filter.mp ha).2
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact congrArg (sq ^ ·) (by omega)
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hsq0.le 2)) (pow_nonneg hsq0.le m)
      have himg : ∑ a ∈ Ineg, (sq ^ 2) ^ (-(m : ℤ) - a - 1).toNat =
          ∑ j ∈ Ineg.image (fun a => (-(m : ℤ) - a - 1).toNat), (sq ^ 2) ^ j :=
        (Finset.sum_image (f := fun j : ℕ => (sq ^ 2) ^ j) (fun a ha b hb h => by
          have ha1 := (Finset.mem_filter.mp ha).2; have hb1 := (Finset.mem_filter.mp hb).2; omega)).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (pow_nonneg hsq0.le 2) _)
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haI, ha0⟩
      rw [Finset.mem_Icc] at haI; rw [Finset.mem_range]; omega
    have hgeom : sq ^ 2 * ∑ j ∈ Finset.range U, (sq ^ 2) ^ j ≤ sq ^ 2 / (1 - sq ^ 2) := by
      rw [le_div_iff₀ h1msq2]
      have hg := mul_geom_sum (sq ^ 2) U
      have hp : 0 ≤ (sq ^ 2) ^ U := pow_nonneg (pow_nonneg hsq0.le 2) U
      nlinarith only [hg, hp, hsq0]
    have hmul := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hsq0.le m)
    linarith only [hbij, hmul]
  have hrew : ((m : ℝ) + 1) * sq ^ m + (sq ^ 2 / (1 - sq ^ 2)) * sq ^ m + (sq ^ 2 / (1 - sq ^ 2)) * sq ^ m =
      ((m : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2)) * sq ^ m := by
    field_simp [h1msq2.ne']; ring
  linarith only [hsplit, hmid, hpos_le, hneg_le, hrew]

theorem sum_1D_k1Inf_le {sq : ℝ} (hsq0 : 0 < sq) (hsq1 : sq < 1) (d : ℤ) (U : ℕ)
    (pts : Finset ℤ) (hpts : pts ⊆ Finset.Icc (-(U : ℤ)) (U : ℤ)) :
    ∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), sq ^ (k1Inf a + k1Inf (a + d)) ≤
      ((d.natAbs : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2)) * sq ^ d.natAbs -
        ∑ a ∈ pts, (sq ^ (a.natAbs + (a + d).natAbs) - sq ^ (k1Inf a + k1Inf (a + d))) := by
  have hdiff_nn : ∀ a : ℤ, 0 ≤ sq ^ (a.natAbs + (a + d).natAbs) - sq ^ (k1Inf a + k1Inf (a + d)) := fun a => by
    have hle : a.natAbs + (a + d).natAbs ≤ k1Inf a + k1Inf (a + d) :=
      Nat.add_le_add (k1Inf_ge_natAbs a) (k1Inf_ge_natAbs (a + d))
    have hpow := pow_le_pow_of_le_one hsq0.le hsq1.le hle
    linarith only [hpow]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpts (fun a _ _ => hdiff_nn a)
  have hsub2 : ∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ),
      (sq ^ (a.natAbs + (a + d).natAbs) - sq ^ (k1Inf a + k1Inf (a + d))) =
      (∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), sq ^ (a.natAbs + (a + d).natAbs)) -
      (∑ a ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), sq ^ (k1Inf a + k1Inf (a + d))) :=
    Finset.sum_sub_distrib _ _
  have habs := sum_1D_abs_le hsq0 hsq1 d U
  linarith only [hsub, hsub2, habs]

theorem F1_le_2D_factorized {βD : ℝ} (hβ : 0 < βD) (s : ℤ)
    (pts1 pts2 : ℤ → Finset ℤ)
    (hpts1 : ∀ d, pts1 d ⊆ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ))
    (hpts2 : ∀ d, pts2 d ⊆ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ)) :
    let sq1 := Real.exp (-(βD / 2) * (paramW1 : ℝ))
    let sq2 := Real.exp (-(βD / 2) * (paramW2 : ℝ))
    let r : ℕ := ((-s) % 72).toNat
    let q : ℤ := (s - 71 * (r : ℤ)) / 72
    let f1D : ℝ → (ℤ → Finset ℤ) → ℤ → ℝ := fun sq pts d =>
      ((d.natAbs : ℝ) + (1 + sq ^ 2) / (1 - sq ^ 2)) * sq ^ d.natAbs -
        ∑ a ∈ pts d, (sq ^ (a.natAbs + (a + d).natAbs) - sq ^ (k1Inf a + k1Inf (a + d)))
    F1 βD s ≤ ∑ m ∈ (Finset.Icc (-7 : ℤ) 6).filter (fun m =>
        ((r : ℤ) + 72 * m).natAbs ≤ 2 * paramU ∧ (q - 71 * m).natAbs ≤ 2 * paramU),
      f1D sq1 pts1 ((r : ℤ) + 72 * m) * f1D sq2 pts2 (q - 71 * m) := by
  intro sq1 sq2 r q f1D
  have hsq1_pos : 0 < sq1 := Real.exp_pos _
  have hsq2_pos : 0 < sq2 := Real.exp_pos _
  have hsq1_lt1 : sq1 < 1 := by
    dsimp only [sq1]; rw [Real.exp_lt_one_iff]
    have hw1 : (0 : ℝ) < (paramW1 : ℝ) := by rw [paramW1_def]; positivity
    nlinarith
  have hsq2_lt1 : sq2 < 1 := by
    dsimp only [sq2]; rw [Real.exp_lt_one_iff]
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    nlinarith
  have hrs_eq : (paramA1 : ℤ) * r + (paramB1 : ℤ) * q = s := by
    have hr_nn : 0 ≤ (-s) % 72 := Int.emod_nonneg (-s) (by omega)
    have hr_int : (r : ℤ) = (-s) % 72 := Int.toNat_of_nonneg hr_nn
    have hdvd : 72 ∣ s - 71 * (r : ℤ) := by
      refine ⟨-((-s) / 72) - (r : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod (-s) 72; omega
    have hmul : 72 * q = s - 71 * (r : ℤ) := Int.mul_ediv_cancel' hdvd
    rw [paramA1_def, paramB1_def]; omega
  have hr72 : r < 72 := by
    have h1 := Int.emod_nonneg (-s) (by omega : (72 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (-s) (by omega : (0 : ℤ) < 72)
    dsimp only [r]; omega
  let Mfilt : Finset ℤ := (Finset.Icc (-7 : ℤ) 6).filter fun m =>
    ((r : ℤ) + 72 * m).natAbs ≤ 2 * paramU ∧ (q - 71 * m).natAbs ≤ 2 * paramU
  let Dshift : Finset ℤ := (M1 - M1).filter fun d => d + s ∈ M1 - M1
  have hwit : ∀ d ∈ Dshift,
      ∃ (m : ℤ) (a1 a2 : ℤ), m ∈ Mfilt ∧
        a1 ∈ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ) ∧
        a2 ∈ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ) ∧
        (paramA1 : ℤ) * a1 + (paramB1 : ℤ) * a2 = d ∧
        Real.exp (-(βD / 2) * ((cD1Nat d : ℝ) + (cD1Nat (d + s) : ℝ))) ≤
          sq1 ^ (k1Inf a1 + k1Inf (a1 + ((r : ℤ) + 72 * m))) *
          sq2 ^ (k1Inf a2 + k1Inf (a2 + (q - 71 * m))) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdM, hdsM⟩
    rcases cD1Nat_ge_k1Inf hdM with ⟨a1, a2, ha1, ha2, haeq, hacost⟩
    rcases cD1Nat_ge_k1Inf hdsM with ⟨b1, b2, hb1, hb2, hbeq, hbcost⟩
    have hdiff : (paramA1 : ℤ) * (b1 - a1) + (paramB1 : ℤ) * (b2 - a2) =
        (paramA1 : ℤ) * r + (paramB1 : ℤ) * q := by
      rw [hrs_eq]; linarith only [haeq, hbeq]
    rw [paramA1_def, paramB1_def] at hdiff
    let m : ℤ := (b1 - a1 - (r : ℤ)) - (q - (b2 - a2))
    have hm1 : b1 - a1 = (r : ℤ) + 72 * m := by dsimp only [m]; omega
    have hm2 : b2 - a2 = q - 71 * m := by dsimp only [m]; omega
    have hm_bounds : m ∈ Mfilt := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      rw [paramU_def] at ha1 ha2 hb1 hb2 ⊢
      omega
    refine ⟨m, a1, a2, hm_bounds, Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega), haeq, ?_⟩
    have hb1_eq : b1 = a1 + ((r : ℤ) + 72 * m) := by omega
    have hb2_eq : b2 = a2 + (q - 71 * m) := by omega
    rw [← hb1_eq, ← hb2_eq]
    have hpow_eq : sq1 ^ (k1Inf a1 + k1Inf b1) * sq2 ^ (k1Inf a2 + k1Inf b2) =
        Real.exp (-(βD / 2) * (((paramW1 * k1Inf a1 + paramW2 * k1Inf a2) +
          (paramW1 * k1Inf b1 + paramW2 * k1Inf b2) : ℕ) : ℝ)) := by
      dsimp only [sq1, sq2]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hc_r : (((paramW1 * k1Inf a1 + paramW2 * k1Inf a2) +
        (paramW1 * k1Inf b1 + paramW2 * k1Inf b2) : ℕ) : ℝ) ≤ (cD1Nat d : ℝ) + (cD1Nat (d + s) : ℝ) := by
      have : (paramW1 * k1Inf a1 + paramW2 * k1Inf a2) + (paramW1 * k1Inf b1 + paramW2 * k1Inf b2) ≤
          cD1Nat d + cD1Nat (d + s) := Nat.add_le_add hacost hbcost
      exact_mod_cast this
    nlinarith only [hβ, hc_r]
  choose mOf a1Of a2Of hmMem ha1Mem ha2Mem haEq hwtLe using fun (d : ℤ) (hd : d ∈ Dshift) => hwit d hd
  let toT : ℤ → ℤ × ℤ × ℤ := fun d => if h : d ∈ Dshift then (mOf d h, a1Of d h, a2Of d h) else (0, 0, 0)
  have hinj : Set.InjOn toT (Dshift : Set ℤ) := by
    intro d1 hd1 d2 hd2 heq
    have h1 := Finset.mem_coe.mp hd1; have h2 := Finset.mem_coe.mp hd2
    simp only [toT, h1, h2, dite_true, Prod.mk.injEq] at heq
    have e1 := haEq d1 h1; have e2 := haEq d2 h2
    rw [heq.2.1, heq.2.2] at e1; linarith only [e1, e2]
  let Box : Finset (ℤ × ℤ × ℤ) :=
    Mfilt ×ˢ (Finset.Icc (-(paramU : ℤ)) (paramU : ℤ) ×ˢ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ))
  have hsub : Dshift.image toT ⊆ Box := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨d, hd, rfl⟩
    simp only [toT, hd, dite_true, Box, Finset.mem_product]
    exact ⟨hmMem d hd, ha1Mem d hd, ha2Mem d hd⟩
  let term : ℤ × ℤ × ℤ → ℝ := fun t =>
    sq1 ^ (k1Inf t.2.1 + k1Inf (t.2.1 + ((r : ℤ) + 72 * t.1))) *
    sq2 ^ (k1Inf t.2.2 + k1Inf (t.2.2 + (q - 71 * t.1)))
  have hsum_le : F1 βD s ≤ ∑ t ∈ Box, term t := by
    rw [F1_def]
    calc ∑ d ∈ Dshift, Real.exp (-(βD / 2) * ((cD1Nat d : ℝ) + (cD1Nat (d + s) : ℝ)))
        ≤ ∑ d ∈ Dshift, term (toT d) := Finset.sum_le_sum fun d hd => by
            simp only [toT, hd, dite_true, term]; exact hwtLe d hd
      _ = ∑ t ∈ Dshift.image toT, term t :=
            (Finset.sum_image (f := term) (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ t ∈ Box, term t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [term]; positivity
  refine hsum_le.trans ?_
  dsimp only [Box]
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.sum_product]
  have hfact : ∑ a1 ∈ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ),
      ∑ a2 ∈ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ), term (m, a1, a2) =
      (∑ a1 ∈ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ),
        sq1 ^ (k1Inf a1 + k1Inf (a1 + ((r : ℤ) + 72 * m)))) *
      (∑ a2 ∈ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ),
        sq2 ^ (k1Inf a2 + k1Inf (a2 + (q - 71 * m)))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only [term]
    exact (Finset.mul_sum _ _ _).symm
  rw [hfact]
  have h1 := sum_1D_k1Inf_le hsq1_pos hsq1_lt1 ((r : ℤ) + 72 * m) paramU
    (pts1 ((r : ℤ) + 72 * m)) (hpts1 ((r : ℤ) + 72 * m))
  have h2 := sum_1D_k1Inf_le hsq2_pos hsq2_lt1 (q - 71 * m) paramU
    (pts2 (q - 71 * m)) (hpts2 (q - 71 * m))
  have h1_nn : 0 ≤ ∑ a1 ∈ Finset.Icc (-(paramU : ℤ)) (paramU : ℤ),
      sq1 ^ (k1Inf a1 + k1Inf (a1 + ((r : ℤ) + 72 * m))) :=
    Finset.sum_nonneg fun _ _ => pow_nonneg hsq1_pos.le _
  exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => pow_nonneg hsq2_pos.le _) (le_trans h1_nn h1)

theorem F1_clean_analytic_ub {βD : ℝ} (hβ : 0 < βD)
    (hc1 : (1 + Real.exp (-βD * (paramW1 : ℝ))) / (1 - Real.exp (-βD * (paramW1 : ℝ))) ≤ 10)
    (hc2 : (1 + Real.exp (-βD * (paramW2 : ℝ))) / (1 - Real.exp (-βD * (paramW2 : ℝ))) ≤ 10)
    {s : ℤ} (hs : 5112 ≤ s.natAbs) :
    let βex : ℝ := βD * (paramW2 : ℝ) / 144
    F1 βD s ≤
      (((s.natAbs : ℝ) / 5112 + 1) * ((s.natAbs : ℝ) / 142 + 10) ^ 2 +
        164 * ((s.natAbs : ℝ) / 71 + 82) +
        14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) *
      Real.exp (-βex * (s.natAbs : ℝ)) := by
  intro βex
  suffices hpos : ∀ s0 : ℤ, 5112 ≤ s0 →
      F1 βD s0 ≤
        (((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 +
          164 * ((s0 : ℝ) / 71 + 82) +
          14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366)) *
        Real.exp (-βex * (s0 : ℝ)) by
    rcases Int.natAbs_eq s with h | h
    · have h0 := hpos s (by omega)
      have hcast : (s : ℝ) = (s.natAbs : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h
        simpa only [Int.cast_natCast] using this
      rwa [hcast] at h0
    · have h0 := hpos (-s) (by omega)
      rw [F1_neg] at h0
      have hcast : ((-s : ℤ) : ℝ) = (s.natAbs : ℝ) := by
        have h1 : (-s : ℤ) = (s.natAbs : ℤ) := by omega
        have := congrArg (Int.cast (R := ℝ)) h1
        simpa only [Int.cast_natCast] using this
      rwa [hcast] at h0
  intro s0 hs0
  have h2D := F1_le_2D_factorized hβ s0 (fun _ => ∅) (fun _ => ∅)
    (fun _ => Finset.empty_subset _) (fun _ => Finset.empty_subset _)
  refine h2D.trans ?_
  let r : ℕ := ((-s0) % 72).toNat
  let q : ℤ := (s0 - 71 * (r : ℤ)) / 72
  have hr72 : r < 72 := by
    have := Int.emod_nonneg (-s0) (by omega : (72 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (-s0) (by omega : (0 : ℤ) < 72)
    dsimp only [r]; omega
  have hrs_eq : 71 * (r : ℤ) + 72 * q = s0 := by
    have hr_nn : 0 ≤ (-s0) % 72 := Int.emod_nonneg (-s0) (by omega)
    have hr_int : (r : ℤ) = (-s0) % 72 := Int.toNat_of_nonneg hr_nn
    have hdvd : 72 ∣ s0 - 71 * (r : ℤ) := by
      refine ⟨-((-s0) / 72) - (r : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod (-s0) 72; omega
    have hmul : 72 * q = s0 - 71 * (r : ℤ) := Int.mul_ediv_cancel' hdvd
    omega
  have hq_nn : 0 ≤ q := by omega
  let sq1 := Real.exp (-(βD / 2) * (paramW1 : ℝ))
  let sq2 := Real.exp (-(βD / 2) * (paramW2 : ℝ))
  have hsq1_sq : sq1 ^ 2 = Real.exp (-βD * (paramW1 : ℝ)) := by
    dsimp only [sq1]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2_sq : sq2 ^ 2 = Real.exp (-βD * (paramW2 : ℝ)) := by
    dsimp only [sq2]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hws : (paramB1 : ℝ) * (paramW1 : ℝ) ≥ (paramA1 : ℝ) * (paramW2 : ℝ) := by
    have := weight_shift_pos; exact_mod_cast le_of_lt this
  rw [paramA1_def, paramB1_def] at hws; push_cast at hws
  have hexp_bound : ∀ a b : ℤ,
      sq1 ^ a.natAbs * sq2 ^ b.natAbs ≤ Real.exp (-βex * (71 * (a.natAbs : ℝ) + 72 * (b.natAbs : ℝ))) := by
    intro a b
    dsimp only [sq1, sq2, βex]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
    have h1 : (paramW2 : ℝ) / 72 * (71 * (a.natAbs : ℝ)) ≤ (paramW1 : ℝ) * (a.natAbs : ℝ) := by
      nlinarith only [hws, ha_nn]
    nlinarith only [hβ, h1]
  let Mset := (Finset.Icc (-7 : ℤ) 6).filter fun m =>
    ((r : ℤ) + 72 * m).natAbs ≤ 2 * paramU ∧ (q - 71 * m).natAbs ≤ 2 * paramU
  let mHi : ℤ := q / 71
  have hmHi_nn : 0 ≤ mHi := Int.ediv_nonneg hq_nn (by omega)
  let MA := Mset.filter fun m => 0 ≤ m ∧ m ≤ mHi
  let MB := Mset.filter fun m => m = -1 ∨ m = mHi + 1
  let MC := Mset.filter fun m => m ≤ -2 ∨ mHi + 2 ≤ m
  let termM : ℤ → ℝ := fun m =>
    (((r : ℤ) + 72 * m).natAbs + (1 + sq1 ^ 2) / (1 - sq1 ^ 2)) * sq1 ^ ((r : ℤ) + 72 * m).natAbs *
    (((q - 71 * m).natAbs + (1 + sq2 ^ 2) / (1 - sq2 ^ 2)) * sq2 ^ (q - 71 * m).natAbs)
  have hsimp : ∑ m ∈ Mset,
      ((((((r : ℤ) + 72 * m).natAbs : ℝ) + (1 + sq1 ^ 2) / (1 - sq1 ^ 2)) * sq1 ^ ((r : ℤ) + 72 * m).natAbs -
        ∑ a ∈ (∅ : Finset ℤ), (sq1 ^ (a.natAbs + (a + ((r : ℤ) + 72 * m)).natAbs) -
          sq1 ^ (k1Inf a + k1Inf (a + ((r : ℤ) + 72 * m))))) *
       ((((q - 71 * m).natAbs : ℝ) + (1 + sq2 ^ 2) / (1 - sq2 ^ 2)) * sq2 ^ (q - 71 * m).natAbs -
        ∑ a ∈ (∅ : Finset ℤ), (sq2 ^ (a.natAbs + (a + (q - 71 * m)).natAbs) -
          sq2 ^ (k1Inf a + k1Inf (a + (q - 71 * m)))))) = ∑ m ∈ Mset, termM m := by
    refine Finset.sum_congr rfl fun m _ => by simp only [Finset.sum_empty, sub_zero, termM]
  rw [hsimp]
  have hpartM : ∑ m ∈ Mset, termM m = (∑ m ∈ MA, termM m) + (∑ m ∈ MB, termM m) + (∑ m ∈ MC, termM m) := by
    have hd1 : Disjoint MA MB := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [MA, MB, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (MA ∪ MB) MC := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [MA, MB, MC, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hu : MA ∪ MB ∪ MC = Mset := by
      ext m; simp only [MA, MB, MC, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : 0 ≤ m ∧ m ≤ mHi
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · by_cases h2 : m = -1 ∨ m = mHi + 1
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr ⟨h, by omega⟩
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
  rw [hpartM]
  have hterm_le : ∀ m : ℤ, termM m ≤
      ((((r : ℤ) + 72 * m).natAbs : ℝ) + 10) * (((q - 71 * m).natAbs : ℝ) + 10) *
      Real.exp (-βex * (71 * (((r : ℤ) + 72 * m).natAbs : ℝ) + 72 * ((q - 71 * m).natAbs : ℝ))) := by
    intro m
    dsimp only [termM]
    rw [hsq1_sq, hsq2_sq]
    have h1 : ((((r : ℤ) + 72 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW1 : ℝ))) /
        (1 - Real.exp (-βD * (paramW1 : ℝ)))) ≤ (((r : ℤ) + 72 * m).natAbs : ℝ) + 10 := by linarith only [hc1]
    have h2 : (((q - 71 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW2 : ℝ))) /
        (1 - Real.exp (-βD * (paramW2 : ℝ)))) ≤ ((q - 71 * m).natAbs : ℝ) + 10 := by linarith only [hc2]
    have h1_nn : 0 ≤ (((r : ℤ) + 72 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW1 : ℝ))) /
        (1 - Real.exp (-βD * (paramW1 : ℝ))) := by
      have hw1 : (0 : ℝ) < (paramW1 : ℝ) := by rw [paramW1_def]; positivity
      have : 0 < 1 - Real.exp (-βD * (paramW1 : ℝ)) := by rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
      positivity
    have h2_nn : 0 ≤ ((q - 71 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW2 : ℝ))) /
        (1 - Real.exp (-βD * (paramW2 : ℝ))) := by
      have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
      have : 0 < 1 - Real.exp (-βD * (paramW2 : ℝ)) := by rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
      positivity
    have hp := mul_le_mul h1 h2 h2_nn (by positivity)
    have he := hexp_bound ((r : ℤ) + 72 * m) (q - 71 * m)
    rw [show ((((r : ℤ) + 72 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW1 : ℝ))) /
          (1 - Real.exp (-βD * (paramW1 : ℝ)))) * sq1 ^ ((r : ℤ) + 72 * m).natAbs *
        ((((q - 71 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW2 : ℝ))) /
          (1 - Real.exp (-βD * (paramW2 : ℝ)))) * sq2 ^ (q - 71 * m).natAbs) =
        (((((r : ℤ) + 72 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW1 : ℝ))) /
          (1 - Real.exp (-βD * (paramW1 : ℝ)))) *
         (((q - 71 * m).natAbs : ℝ) + (1 + Real.exp (-βD * (paramW2 : ℝ))) /
          (1 - Real.exp (-βD * (paramW2 : ℝ))))) *
        (sq1 ^ ((r : ℤ) + 72 * m).natAbs * sq2 ^ (q - 71 * m).natAbs) by ring]
    exact mul_le_mul hp he (by positivity) (by positivity)
  have hβex_pos : 0 < βex := by
    have hw2 : (0 : ℝ) < (paramW2 : ℝ) := by rw [paramW2_def]; positivity
    dsimp only [βex]; positivity
  have hMA : ∑ m ∈ MA, termM m ≤ ((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 * Real.exp (-βex * (s0 : ℝ)) := by
    have hpt : ∀ m ∈ MA, termM m ≤ ((s0 : ℝ) / 142 + 10) ^ 2 * Real.exp (-βex * (s0 : ℝ)) := by
      intro m hm
      have hcond := (Finset.mem_filter.mp hm).2
      have ha_nn : 0 ≤ (r : ℤ) + 72 * m := by omega
      have hb_nn : 0 ≤ q - 71 * m := by dsimp only [mHi] at hcond; omega
      have hsum_eq : 71 * (((r : ℤ) + 72 * m).natAbs : ℤ) + 72 * ((q - 71 * m).natAbs : ℤ) = s0 := by omega
      have hsum_r : 71 * (((r : ℤ) + 72 * m).natAbs : ℝ) + 72 * ((q - 71 * m).natAbs : ℝ) = (s0 : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hsum_eq
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using this
      have ham : ((((r : ℤ) + 72 * m).natAbs : ℝ) + 10) * (((q - 71 * m).natAbs : ℝ) + 10) ≤
          ((s0 : ℝ) / 142 + 10) ^ 2 := by
        have ha_r : (0 : ℝ) ≤ (((r : ℤ) + 72 * m).natAbs : ℝ) := Nat.cast_nonneg _
        have hb_r : (0 : ℝ) ≤ ((q - 71 * m).natAbs : ℝ) := Nat.cast_nonneg _
        have hsum_ab : (((r : ℤ) + 72 * m).natAbs : ℝ) + ((q - 71 * m).natAbs : ℝ) ≤ (s0 : ℝ) / 71 := by
          nlinarith only [hsum_r, hb_r]
        nlinarith only [sq_nonneg ((((r : ℤ) + 72 * m).natAbs : ℝ) - ((q - 71 * m).natAbs : ℝ)), hsum_ab, ha_r, hb_r]
      refine (hterm_le m).trans ?_
      rw [hsum_r]
      exact mul_le_mul_of_nonneg_right ham (Real.exp_pos _).le
    have hcard : (MA.card : ℝ) ≤ (s0 : ℝ) / 5112 + 1 := by
      have hsub : MA ⊆ Finset.Icc 0 mHi := fun m hm => Finset.mem_Icc.mpr (Finset.mem_filter.mp hm).2
      have hle := Finset.card_le_card hsub
      rw [Int.card_Icc] at hle
      have h5112 : 5112 * mHi ≤ s0 := by dsimp only [mHi]; omega
      have hle_z : (MA.card : ℤ) ≤ mHi + 1 := by omega
      have hle_r : (MA.card : ℝ) ≤ (mHi : ℝ) + 1 := by
        have := Int.cast_le (R := ℝ).mpr hle_z; push_cast at this; exact this
      have h5112_r : 5112 * (mHi : ℝ) ≤ (s0 : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr h5112; push_cast at this; exact this
      linarith only [hle_r, h5112_r]
    calc ∑ m ∈ MA, termM m
        ≤ ∑ _m ∈ MA, ((s0 : ℝ) / 142 + 10) ^ 2 * Real.exp (-βex * (s0 : ℝ)) := Finset.sum_le_sum hpt
      _ = (MA.card : ℝ) * (((s0 : ℝ) / 142 + 10) ^ 2 * Real.exp (-βex * (s0 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((s0 : ℝ) / 5112 + 1) * (((s0 : ℝ) / 142 + 10) ^ 2 * Real.exp (-βex * (s0 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((s0 : ℝ) / 5112 + 1) * ((s0 : ℝ) / 142 + 10) ^ 2 * Real.exp (-βex * (s0 : ℝ)) := by ring
  have hMB : ∑ m ∈ MB, termM m ≤ 164 * ((s0 : ℝ) / 71 + 82) * Real.exp (-βex * (s0 : ℝ)) := by
    have hpt : ∀ m ∈ MB, termM m ≤ 82 * ((s0 : ℝ) / 71 + 82) * Real.exp (-βex * (s0 : ℝ)) := by
      intro m hm
      have hcond := (Finset.mem_filter.mp hm).2
      have htri : s0 ≤ 71 * (((r : ℤ) + 72 * m).natAbs : ℤ) + 72 * ((q - 71 * m).natAbs : ℤ) := by omega
      have htri_r : (s0 : ℝ) ≤ 71 * (((r : ℤ) + 72 * m).natAbs : ℝ) + 72 * ((q - 71 * m).natAbs : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr htri
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using this
      have hexp : Real.exp (-βex * (71 * (((r : ℤ) + 72 * m).natAbs : ℝ) + 72 * ((q - 71 * m).natAbs : ℝ))) ≤
          Real.exp (-βex * (s0 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hβex_pos, htri_r])
      have hpref : ((((r : ℤ) + 72 * m).natAbs : ℝ) + 10) * (((q - 71 * m).natAbs : ℝ) + 10) ≤
          82 * ((s0 : ℝ) / 71 + 82) := by
        rcases hcond with rfl | rfl
        · have ha_le : (((r : ℤ) + 72 * (-1)).natAbs : ℝ) ≤ 72 := by exact_mod_cast (by omega : ((r : ℤ) + 72 * (-1)).natAbs ≤ 72)
          have hb_le : ((q - 71 * (-1)).natAbs : ℝ) ≤ (s0 : ℝ) / 71 + 72 := by
            have h1 : 71 * ((q - 71 * (-1)).natAbs : ℤ) ≤ s0 + 71 * 72 := by omega
            have hr' : 71 * ((q - 71 * (-1)).natAbs : ℝ) ≤ (s0 : ℝ) + 71 * 72 := by
              have := Int.cast_le (R := ℝ).mpr h1
              simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using this
            rw [show (s0 : ℝ) / 71 + 72 = ((s0 : ℝ) + 71 * 72) / 71 by ring]
            exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 71)).mpr (by linarith only [hr'])
          have h1' : (((r : ℤ) + 72 * (-1)).natAbs : ℝ) + 10 ≤ 82 := by linarith only [ha_le]
          have h2' : ((q - 71 * (-1)).natAbs : ℝ) + 10 ≤ (s0 : ℝ) / 71 + 82 := by linarith only [hb_le]
          exact mul_le_mul h1' h2' (by positivity) (by norm_num)
        · have hb_le : ((q - 71 * (mHi + 1)).natAbs : ℝ) ≤ 72 := by
            have : (q - 71 * (mHi + 1)).natAbs ≤ 72 := by dsimp only [mHi]; omega
            exact_mod_cast this
          have ha_le : (((r : ℤ) + 72 * (mHi + 1)).natAbs : ℝ) ≤ (s0 : ℝ) / 71 + 72 := by
            have h1 : 71 * (((r : ℤ) + 72 * (mHi + 1)).natAbs : ℤ) ≤ s0 + 71 * 72 := by dsimp only [mHi]; omega
            have hr' : 71 * (((r : ℤ) + 72 * (mHi + 1)).natAbs : ℝ) ≤ (s0 : ℝ) + 71 * 72 := by
              have := Int.cast_le (R := ℝ).mpr h1
              simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using this
            rw [show (s0 : ℝ) / 71 + 72 = ((s0 : ℝ) + 71 * 72) / 71 by ring]
            exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 71)).mpr (by linarith only [hr'])
          have h1' : (((r : ℤ) + 72 * (mHi + 1)).natAbs : ℝ) + 10 ≤ (s0 : ℝ) / 71 + 82 := by linarith only [ha_le]
          have h2' : ((q - 71 * (mHi + 1)).natAbs : ℝ) + 10 ≤ 82 := by linarith only [hb_le]
          have hs0_nn : (0 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ s0)
          calc _ ≤ ((s0 : ℝ) / 71 + 82) * 82 := mul_le_mul h1' h2' (by positivity) (by linarith only [hs0_nn])
            _ = 82 * ((s0 : ℝ) / 71 + 82) := mul_comm _ _
      exact (hterm_le m).trans (mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity))
    have hcard : MB.card ≤ 2 := by
      have hsub : MB ⊆ ({-1, mHi + 1} : Finset ℤ) := fun m hm => by
        rcases (Finset.mem_filter.mp hm).2 with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hcr : (MB.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hs0_nn : (0 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ s0)
    calc ∑ m ∈ MB, termM m
        ≤ ∑ _m ∈ MB, 82 * ((s0 : ℝ) / 71 + 82) * Real.exp (-βex * (s0 : ℝ)) := Finset.sum_le_sum hpt
      _ = (MB.card : ℝ) * (82 * ((s0 : ℝ) / 71 + 82) * Real.exp (-βex * (s0 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (82 * ((s0 : ℝ) / 71 + 82) * Real.exp (-βex * (s0 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = 164 * ((s0 : ℝ) / 71 + 82) * Real.exp (-βex * (s0 : ℝ)) := by ring
  have hMC : ∑ m ∈ MC, termM m ≤ 14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366) * Real.exp (-βex * (s0 : ℝ)) := by
    have hpt : ∀ m ∈ MC, termM m ≤ (510 : ℝ) ^ 2 * Real.exp (-βex * 10366) * Real.exp (-βex * (s0 : ℝ)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmM, hcond⟩
      rcases (Finset.mem_filter.mp hmM).2 with ⟨ha500, hb500⟩
      rw [paramU_def] at ha500 hb500
      have ha_r : (((r : ℤ) + 72 * m).natAbs : ℝ) ≤ 500 := by exact_mod_cast ha500
      have hb_r : ((q - 71 * m).natAbs : ℝ) ≤ 500 := by exact_mod_cast hb500
      have hpref : ((((r : ℤ) + 72 * m).natAbs : ℝ) + 10) * (((q - 71 * m).natAbs : ℝ) + 10) ≤ (510 : ℝ) ^ 2 := by
        nlinarith only [ha_r, hb_r, show (0 : ℝ) ≤ (((r : ℤ) + 72 * m).natAbs : ℝ) from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ ((q - 71 * m).natAbs : ℝ) from Nat.cast_nonneg _]
      have hexcess : s0 + 10366 ≤ 71 * (((r : ℤ) + 72 * m).natAbs : ℤ) + 72 * ((q - 71 * m).natAbs : ℤ) := by
        rcases hcond with h1 | h2
        · omega
        · dsimp only [mHi] at h2; omega
      have hexcess_r : (s0 : ℝ) + 10366 ≤ 71 * (((r : ℤ) + 72 * m).natAbs : ℝ) + 72 * ((q - 71 * m).natAbs : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr hexcess
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using this
      have hexp : Real.exp (-βex * (71 * (((r : ℤ) + 72 * m).natAbs : ℝ) + 72 * ((q - 71 * m).natAbs : ℝ))) ≤
          Real.exp (-βex * 10366) * Real.exp (-βex * (s0 : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hβex_pos, hexcess_r]
      exact (hterm_le m).trans (by
        have := mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
        linarith only [this])
    have hcard : MC.card ≤ 14 := by
      have hsub : MC ⊆ Finset.Icc (-7 : ℤ) 6 := fun m hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
      have hle := Finset.card_le_card hsub
      rw [Int.card_Icc] at hle
      omega
    have hcr : (MC.card : ℝ) ≤ 14 := by exact_mod_cast hcard
    calc ∑ m ∈ MC, termM m
        ≤ ∑ _m ∈ MC, (510 : ℝ) ^ 2 * Real.exp (-βex * 10366) * Real.exp (-βex * (s0 : ℝ)) := Finset.sum_le_sum hpt
      _ = (MC.card : ℝ) * ((510 : ℝ) ^ 2 * Real.exp (-βex * 10366) * Real.exp (-βex * (s0 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 14 * ((510 : ℝ) ^ 2 * Real.exp (-βex * 10366) * Real.exp (-βex * (s0 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = 14 * (510 : ℝ) ^ 2 * Real.exp (-βex * 10366) * Real.exp (-βex * (s0 : ℝ)) := by ring
  linarith only [hMA, hMB, hMC]


theorem clean_envelope_pow_bound {βex C0 s0 : ℝ} {k : ℕ} {s : ℝ}
    (_hβ : 0 < βex) (hs0 : 0 < s0) (h3 : 3 ≤ βex * s0)
    (hC0_ge : 1000 ≤ C0) (hk : 1 ≤ k) (hs_ge : (k : ℝ) * s0 ≤ s)
    {c3 c2 c1 c0 : ℝ} (_hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0)
    (hC0_eq : C0 = c3 * s0 ^ 3 + c2 * s0 ^ 2 + c1 * s0 + c0) :
    (c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0) * Real.exp (-βex * s) ≤
      (C0 * Real.exp (-βex * s0)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hk_pos hs0) hs_ge
  let lam : ℝ := s / ((k : ℝ) * s0)
  have hlam_ge1 : 1 ≤ lam := (one_le_div (mul_pos hk_pos hs0)).mpr hs_ge
  have hs_eq : s = lam * ((k : ℝ) * s0) := (div_mul_cancel₀ s (mul_pos hk_pos hs0).ne').symm
  have hP_le : c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0 ≤ (lam * (k : ℝ)) ^ 3 * C0 := by
    have hlk : 1 ≤ lam * (k : ℝ) := by nlinarith only [hlam_ge1, hk_pos, show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    have hlk2 : lam * (k : ℝ) ≤ (lam * (k : ℝ)) ^ 2 := by nlinarith only [hlk]
    have hlk3 : (lam * (k : ℝ)) ^ 2 ≤ (lam * (k : ℝ)) ^ 3 := by nlinarith only [hlk, hlk2]
    have hlk13 : 1 ≤ (lam * (k : ℝ)) ^ 3 := by linarith only [hlk, hlk2, hlk3]
    have hs_eq' : s = (lam * (k : ℝ)) * s0 := by rw [hs_eq]; ring
    rw [hs_eq', hC0_eq]
    have t3 : c3 * ((lam * (k : ℝ)) * s0) ^ 3 = (lam * (k : ℝ)) ^ 3 * (c3 * s0 ^ 3) := by ring
    have t2 : c2 * ((lam * (k : ℝ)) * s0) ^ 2 ≤ (lam * (k : ℝ)) ^ 3 * (c2 * s0 ^ 2) := by
      have : c2 * ((lam * (k : ℝ)) * s0) ^ 2 = (lam * (k : ℝ)) ^ 2 * (c2 * s0 ^ 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hlk3 (by positivity)
    have t1 : c1 * ((lam * (k : ℝ)) * s0) ≤ (lam * (k : ℝ)) ^ 3 * (c1 * s0) := by
      have : c1 * ((lam * (k : ℝ)) * s0) = (lam * (k : ℝ)) * (c1 * s0) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (hlk2.trans hlk3) (by positivity)
    have t0 : c0 ≤ (lam * (k : ℝ)) ^ 3 * c0 := by nlinarith only [hlk13, hc0]
    linarith only [t3, t2, t1, t0]
  have hlam_exp : lam ^ 3 * Real.exp (-βex * s) ≤ Real.exp (-βex * ((k : ℝ) * s0)) := by
    have h1 : lam ≤ Real.exp (lam - 1) := by linarith only [Real.add_one_le_exp (lam - 1)]
    have h3lam : lam ^ 3 ≤ Real.exp (3 * (lam - 1)) := by
      calc lam ^ 3 ≤ (Real.exp (lam - 1)) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
        _ = Real.exp (3 * (lam - 1)) := by rw [← Real.exp_nat_mul]; congr 1
    calc lam ^ 3 * Real.exp (-βex * s)
        ≤ Real.exp (3 * (lam - 1)) * Real.exp (-βex * s) := mul_le_mul_of_nonneg_right h3lam (Real.exp_pos _).le
      _ = Real.exp (3 * (lam - 1) + (-βex * s)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-βex * ((k : ℝ) * s0)) := by
          apply Real.exp_le_exp.mpr
          have hdiff : s - (k : ℝ) * s0 = (lam - 1) * ((k : ℝ) * s0) := by rw [hs_eq]; ring
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hlam0 : 0 ≤ lam - 1 := by linarith only [hlam_ge1]
          have h3k : 3 ≤ βex * ((k : ℝ) * s0) := by nlinarith only [h3, hk1, hs0]
          have h1 : 3 * (lam - 1) ≤ βex * ((lam - 1) * ((k : ℝ) * s0)) := by nlinarith only [hlam0, h3k]
          rw [← hdiff] at h1
          linarith only [h1]
  have hk3_le : (k : ℝ) ^ 3 * C0 ≤ C0 ^ k := by
    have hk_pow10 : ∀ n : ℕ, n + 1 ≤ 10 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have : 10 ^ (m + 1) = 10 * 10 ^ m := by ring
        omega
    have hk_le : k ≤ 10 ^ (k - 1) := by
      have := hk_pow10 (k - 1)
      have hrew : k - 1 + 1 = k := by omega
      rwa [hrew] at this
    have hk3_nat : k ^ 3 ≤ 1000 ^ (k - 1) := by
      calc k ^ 3 ≤ (10 ^ (k - 1)) ^ 3 := Nat.pow_le_pow_left hk_le 3
        _ = (10 ^ 3) ^ (k - 1) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 1000 ^ (k - 1) := by norm_num
    have hk3_r : (k : ℝ) ^ 3 ≤ (1000 : ℝ) ^ (k - 1) := by exact_mod_cast hk3_nat
    have hC0_pow : (1000 : ℝ) ^ (k - 1) ≤ C0 ^ (k - 1) := pow_le_pow_left₀ (by positivity) hC0_ge (k - 1)
    have hC0_split : C0 ^ (k - 1) * C0 = C0 ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    nlinarith only [hk3_r, hC0_pow, hC0_split, hC0_ge]
  have hexp_pow : Real.exp (-βex * ((k : ℝ) * s0)) = (Real.exp (-βex * s0)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc (c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0) * Real.exp (-βex * s)
      ≤ ((lam * (k : ℝ)) ^ 3 * C0) * Real.exp (-βex * s) := mul_le_mul_of_nonneg_right hP_le (Real.exp_pos _).le
    _ = ((k : ℝ) ^ 3 * C0) * (lam ^ 3 * Real.exp (-βex * s)) := by ring
    _ ≤ (C0 ^ k) * Real.exp (-βex * ((k : ℝ) * s0)) :=
          mul_le_mul hk3_le hlam_exp (by positivity) (pow_nonneg (by linarith only [hC0_ge]) k)
    _ = (C0 * Real.exp (-βex * s0)) ^ k := by rw [hexp_pow, mul_pow]

end C3eDual

end
