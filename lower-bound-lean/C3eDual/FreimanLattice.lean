module

public import C3eDual.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace C3eDual

open scoped BigOperators

theorem baseQProj_injective_of_abs_le {Q M : ℤ} {N : ℕ}
    (hM : 0 ≤ M) (hQ : 2 * M < Q)
    {u v : Fin N → ℤ}
    (hu : ∀ j, |u j| ≤ M) (hv : ∀ j, |v j| ≤ M)
    (heq : baseQProj Q u = baseQProj Q v) : u = v := by
  have hQpos : 0 < Q := by omega
  have hzero : ∀ (n : ℕ) (w : Fin n → ℤ),
      (∀ j, |w j| < Q) → (∑ j : Fin n, w j * Q ^ j.val = 0) → ∀ j, w j = 0 := by
    intro n
    induction n with
    | zero => intro _ _ _ j; exact j.elim0
    | succ k ih =>
      intro w hw hsum
      have hsplit : ∑ j : Fin (k + 1), w j * Q ^ j.val =
          w 0 + Q * ∑ j : Fin k, w j.succ * Q ^ j.val := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
        ring
      rw [hsplit] at hsum
      have hdvd : Q ∣ w 0 := by
        refine ⟨-(∑ j : Fin k, w j.succ * Q ^ j.val), ?_⟩
        linarith
      have hw0_lt : |w 0| < Q := hw 0
      have hw0 : w 0 = 0 := by
        rcases hdvd with ⟨c, hc⟩
        have hlt : |Q * c| < Q := by rwa [← hc]
        rw [abs_mul, abs_of_pos hQpos] at hlt
        have hc0 : |c| = 0 := by have := abs_nonneg c; nlinarith
        have : c = 0 := abs_eq_zero.mp hc0
        subst this; omega
      have hrest : ∑ j : Fin k, w j.succ * Q ^ j.val = 0 := by
        have hmul : Q * ∑ j : Fin k, w j.succ * Q ^ j.val = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hQpos)
      have htail := ih (fun j => w j.succ) (fun j => hw j.succ) hrest
      intro j
      refine Fin.cases hw0 htail j
  have hdiff_sum : ∑ j : Fin N, (u j - v j) * Q ^ j.val = 0 := by
    have : ∑ j : Fin N, (u j - v j) * Q ^ j.val =
        baseQProj Q u - baseQProj Q v := by
      simp only [baseQProj_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    linarith
  have hdiff_lt : ∀ j, |u j - v j| < Q := by
    intro j
    have h1 := hu j
    have h2 := hv j
    have h3 : |u j - v j| ≤ |u j| + |v j| := abs_sub (u j) (v j)
    linarith
  have hall := hzero N (fun j => u j - v j) hdiff_lt hdiff_sum
  funext j
  linarith [hall j]

theorem baseQProj_add {Q : ℤ} {N : ℕ} (u v : Fin N → ℤ) :
    baseQProj Q (fun j => u j + v j) = baseQProj Q u + baseQProj Q v := by
  simp only [baseQProj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; ring

theorem baseQProj_sub {Q : ℤ} {N : ℕ} (u v : Fin N → ℤ) :
    baseQProj Q (fun j => u j - v j) = baseQProj Q u - baseQProj Q v := by
  simp only [baseQProj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; ring

theorem baseQProj_injOn_sums {Q B : ℤ} {N : ℕ} (hB : 0 ≤ B) (hQ : 4 * B < Q)
    {u v : Fin N → ℤ}
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 2 * B) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 2 * B)
    (heq : baseQProj Q u = baseQProj Q v) : u = v := by
  refine baseQProj_injective_of_abs_le (M := 2 * B) (by linarith) (by linarith) ?_ ?_ heq
  · intro j; rw [abs_of_nonneg (hu j).1]; exact (hu j).2
  · intro j; rw [abs_of_nonneg (hv j).1]; exact (hv j).2

theorem baseQProj_injOn_diffs {Q B : ℤ} {N : ℕ} (hB : 0 ≤ B) (hQ : 2 * B < Q)
    {u v : Fin N → ℤ}
    (hu : ∀ j, |u j| ≤ B) (hv : ∀ j, |v j| ≤ B)
    (heq : baseQProj Q u = baseQProj Q v) : u = v :=
  baseQProj_injective_of_abs_le hB hQ hu hv heq

theorem coprime_paramAB : Nat.Coprime paramA paramB := by
  rw [paramA_def, paramB_def]
  decide

private theorem natCoprime_to_isCoprime_int {A B : ℕ} (hcop : Nat.Coprime A B) :
    IsCoprime (A : ℤ) (B : ℤ) := by
  refine ⟨Nat.gcdA A B, Nat.gcdB A B, ?_⟩
  have h := Nat.gcd_eq_gcd_ab A B
  rw [hcop.gcd_eq_one] at h
  push_cast at h
  linarith

theorem kernel_basis_exists {A B L : ℕ} (hcop : Nat.Coprime A B)
    (u : Fin L → ℤ) (hker : geomProj A B L u = 0) :
    ∃ k : ℕ → ℤ, k 0 = 0 ∧ k L = 0 ∧
      ∀ i : Fin L, u i = k i.val * (A : ℤ) - k (i.val + 1) * (B : ℤ) := by
  induction L with
  | zero =>
    exact ⟨fun _ => 0, rfl, rfl, fun i => i.elim0⟩
  | succ m ih =>
    cases m with
    | zero =>
      have hu0 : u 0 = 0 := by
        rw [geomProj_def] at hker
        change ∑ i : Fin 1, geomWeight A B 1 i.val * u i = 0 at hker
        rw [Fin.sum_univ_one] at hker
        simp only [Fin.val_zero, geomWeight_def, Nat.sub_self, pow_zero, mul_one, one_mul] at hker
        exact hker
      refine ⟨fun _ => 0, rfl, rfl, fun i => ?_⟩
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simpa using hu0
    | succ r =>
      have hsplit : geomProj A B (r + 2) u =
          (A : ℤ) * (∑ i : Fin (r + 1), geomWeight A B (r + 1) i.val * u i.castSucc) +
          (B : ℤ) ^ (r + 1) * u (Fin.last (r + 1)) := by
        rw [geomProj_def, Fin.sum_univ_castSucc]
        simp only [geomWeight_def, Fin.val_castSucc, Fin.val_last, Finset.mul_sum]
        have hlast0 : r + 2 - 1 - (r + 1) = 0 := by omega
        rw [hlast0, pow_zero, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hexp : r + 2 - 1 - i.val = (r + 1 - 1 - i.val) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hsplit] at hker
      by_cases hA0 : A = 0
      · subst hA0
        have hB1 : B = 1 := by simpa [Nat.Coprime] using hcop
        subst hB1
        have hulast : u (Fin.last (r + 1)) = 0 := by
          simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_pow, one_mul] at hker
          exact hker
        refine ⟨fun t => if h : 1 ≤ t ∧ t ≤ r + 1 then -u ⟨t - 1, by omega⟩ else 0,
          by simp, by simp, fun i => ?_⟩
        simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, mul_one]
        by_cases hil : i.val = r + 1
        · have : i = Fin.last (r + 1) := Fin.ext hil
          subst this
          simp [hulast]
        · have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r + 1 := by omega
          simp only [hcond, and_self, dite_true, neg_neg]
          congr 1
      · have hAne : (A : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hA0
        have hcop_pow : IsCoprime (A : ℤ) ((B : ℤ) ^ (r + 1)) := by
          have h := natCoprime_to_isCoprime_int (hcop.pow_right (r + 1))
          push_cast at h
          exact h
        have hdvd_prod : (A : ℤ) ∣ (B : ℤ) ^ (r + 1) * u (Fin.last (r + 1)) := by
          refine ⟨-(∑ i : Fin (r + 1), geomWeight A B (r + 1) i.val * u i.castSucc), ?_⟩
          linarith
        rcases hcop_pow.dvd_of_dvd_mul_left hdvd_prod with ⟨km, hkm⟩
        let u' : Fin (r + 1) → ℤ := fun i =>
          if i.val = r then u i.castSucc + km * (B : ℤ) else u i.castSucc
        have hker' : geomProj A B (r + 1) u' = 0 := by
          have hmul : (A : ℤ) * geomProj A B (r + 1) u' = 0 := by
            have hdiff : geomProj A B (r + 1) u' =
                (∑ i : Fin (r + 1), geomWeight A B (r + 1) i.val * u i.castSucc) +
                (B : ℤ) ^ r * (km * (B : ℤ)) := by
              rw [geomProj_def, Fin.sum_univ_castSucc]
              conv_rhs => rw [Fin.sum_univ_castSucc]
              have hleft : ∑ i : Fin r, geomWeight A B (r + 1) i.castSucc.val * u' i.castSucc =
                  ∑ i : Fin r, geomWeight A B (r + 1) i.castSucc.val * u i.castSucc.castSucc := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hne : i.castSucc.val ≠ r := Nat.ne_of_lt i.isLt
                simp only [u', hne, ite_false]
              rw [hleft]
              simp only [u', Fin.val_last, geomWeight_def, ite_true]
              have hlast0 : r + 1 - 1 - r = 0 := by omega
              rw [hlast0, pow_zero, one_mul]
              ring
            rw [hdiff]
            have hlast_eq : (B : ℤ) ^ (r + 1) * u (Fin.last (r + 1)) =
                (A : ℤ) * ((B : ℤ) ^ r * (km * (B : ℤ))) := by
              rw [hkm, pow_succ]; ring
            linarith
          exact (mul_eq_zero.mp hmul).resolve_left hAne
        rcases ih u' hker' with ⟨k', hk0, hkr, hku'⟩
        refine ⟨fun t => if t = r + 1 then km else if t = r + 2 then 0 else k' t,
          by simp [hk0], by simp, fun i => ?_⟩
        by_cases hil : i.val = r + 1
        · have hi_last : i = Fin.last (r + 1) := Fin.ext hil
          subst hi_last
          simp only [Fin.val_last, ite_true, show r + 1 + 1 ≠ r + 1 by omega, ite_false,
            zero_mul, sub_zero]
          linarith [hkm]
        · let j : Fin (r + 1) := ⟨i.val, by omega⟩
          have hjcast : j.castSucc = i := Fin.ext rfl
          have h1 : i.val ≠ r + 1 := hil
          have h2 : i.val ≠ r + 2 := by omega
          have h3 : i.val + 1 ≠ r + 2 := by omega
          have hspec := hku' j
          by_cases hir : i.val = r
          · have h4 : i.val + 1 = r + 1 := by omega
            have hu'_eq : u' j = u i + km * (B : ℤ) := by
              change (if j.val = r then u j.castSucc + km * (B : ℤ) else u j.castSucc) = u i + km * (B : ℤ)
              rw [hjcast]
              simp only [j, hir, ite_true]
            rw [hu'_eq] at hspec
            have hkr_j : k' (j.val + 1) = 0 := by
              have : j.val + 1 = r + 1 := by simp [j, hir]
              rw [this]; exact hkr
            rw [hkr_j, zero_mul, sub_zero] at hspec
            simp only [h1, h2, h4, ite_false, ite_true]
            change u i = k' j.val * (A : ℤ) - km * (B : ℤ)
            linarith
          · have h4 : i.val + 1 ≠ r + 1 := by omega
            have hu'_eq : u' j = u i := by
              simp [u', j, hir, hjcast]
            rw [hu'_eq] at hspec
            simp only [h1, h2, h4, h3, ite_false]
            exact hspec

theorem telescope_left {A B : ℤ} (k : ℕ → ℤ) :
    ∀ j : ℕ, ∑ i ∈ Finset.range j,
      A ^ (j - 1 - i) * B ^ i * (k i * A - k (i + 1) * B) = k 0 * A ^ j - k j * B ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hprev : ∑ i ∈ Finset.range m,
        A ^ (m - i) * B ^ i * (k i * A - k (i + 1) * B) =
        A * ∑ i ∈ Finset.range m, A ^ (m - 1 - i) * B ^ i * (k i * A - k (i + 1) * B) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hexp : m - i = (m - 1 - i) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    simp only [Nat.add_sub_cancel] at hprev ⊢
    rw [hprev, ih]
    simp only [Nat.sub_self, pow_zero, one_mul, pow_succ']
    ring

private theorem geom_diff_sum (A B : ℤ) :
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
    calc
      (B - A) * (A * ∑ i ∈ Finset.range m, A ^ (m - 1 - i) * B ^ i) + (B - A) * B ^ m
          = A * ((B - A) * ∑ i ∈ Finset.range m, A ^ (m - 1 - i) * B ^ i) + (B - A) * B ^ m := by ring
      _ = A * (B ^ m - A ^ m) + (B - A) * B ^ m := by rw [ih]
      _ = B ^ (m + 1) - A ^ (m + 1) := by rw [pow_succ', pow_succ']; ring

theorem kernel_coord_bound_left {A B D : ℤ} {L : ℕ}
    (hA : 0 < A) (hAB : A < B)
    {k : ℕ → ℤ} (hk0 : k 0 = 0)
    (hu : ∀ i : Fin L, |k i.val * A - k (i.val + 1) * B| ≤ D)
    {j : ℕ} (hj : j ≤ L) :
    B ^ j * (B - A) * |k j| ≤ D * (B ^ j - A ^ j) := by
  have hB : 0 < B := by linarith
  have htele := telescope_left (A := A) (B := B) k j
  rw [hk0, zero_mul, zero_sub] at htele
  have habs : B ^ j * |k j| ≤ ∑ i ∈ Finset.range j, A ^ (j - 1 - i) * B ^ i * D := by
    have h1 : B ^ j * |k j| = |-(k j * B ^ j)| := by
      rw [abs_neg, abs_mul, abs_of_pos (pow_pos hB j)]; ring
    rw [h1, ← htele]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have him : i < j := Finset.mem_range.mp hi
    have hlt : i < L := by omega
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hA _), abs_of_pos (pow_pos hB _)]
    have hcoeff : 0 ≤ A ^ (j - 1 - i) * B ^ i := mul_nonneg (pow_nonneg hA.le _) (pow_nonneg hB.le _)
    exact mul_le_mul_of_nonneg_left (hu ⟨i, hlt⟩) hcoeff
  have hmul : (B - A) * (B ^ j * |k j|) ≤ (B - A) * ∑ i ∈ Finset.range j, A ^ (j - 1 - i) * B ^ i * D :=
    mul_le_mul_of_nonneg_left habs (by linarith)
  have hrhs : (B - A) * ∑ i ∈ Finset.range j, A ^ (j - 1 - i) * B ^ i * D = D * (B ^ j - A ^ j) := by
    rw [← Finset.sum_mul]
    calc
      (B - A) * ((∑ i ∈ Finset.range j, A ^ (j - 1 - i) * B ^ i) * D)
          = D * ((B - A) * ∑ i ∈ Finset.range j, A ^ (j - 1 - i) * B ^ i) := by ring
      _ = D * (B ^ j - A ^ j) := by rw [geom_diff_sum A B j]
  linarith

end C3eDual

end
