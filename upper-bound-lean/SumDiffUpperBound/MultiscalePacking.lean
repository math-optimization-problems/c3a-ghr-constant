module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa


@[expose] public section

open scoped BigOperators Pointwise
open Finset

namespace C3aGHR

def IsAdmissibleGHR (t : ℝ) : Prop :=
  1 < t ∧
    ∃ K : ℝ, 0 < K ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ n₀ : ℕ, ∃ A B : Finset ℤ,
          B.Nonempty ∧ n₀ ≤ A.card ∧
          ((A + B).card : ℝ) ≤ K * (A.card : ℝ) ∧
          c * ((A + B).card : ℝ) ^ t ≤ ((A - B).card : ℝ)

noncomputable def C_3a : ℝ := sSup {t : ℝ | IsAdmissibleGHR t}

noncomputable def pairExponent : ℝ :=
  sInf {lam : ℝ | ∀ X Y : Finset ℤ, ((X - Y).card : ℝ) ≤ ((X + Y).card : ℝ) ^ lam}

lemma card_le_card_add_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hB : B.Nonempty) : A.card ≤ (A + B).card := by
  obtain ⟨b, hb⟩ := hB
  calc A.card = (A.image (· + b)).card :=
        (Finset.card_image_of_injective A (add_left_injective b)).symm
    _ ≤ (A + B).card := Finset.card_le_card fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact Finset.add_mem_add ha hb

lemma nsmul_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) : ∀ n : ℕ, (n • B).Nonempty
  | 0 => ⟨0, by simp⟩
  | n + 1 => by rw [succ_nsmul]; exact (nsmul_nonempty hB n).add hB

lemma card_singleton_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t : G) (S : Finset G) : ({t} + S).card = S.card := by
  have heq : ({t} : Finset G) + S = S.image (fun x => t + x) := by
    ext z; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
    exact ⟨fun ⟨_, h, x, hx, hz⟩ => ⟨x, hx, h ▸ hz⟩, fun ⟨x, hx, hz⟩ => ⟨t, rfl, x, hx, hz⟩⟩
  rw [heq]; exact Finset.card_image_of_injective S (add_right_injective t)

lemma card_nsmul_sub_nsmul_mono {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    (m₁ • B - n₁ • B).card ≤ (m₂ • B - n₂ • B).card := by
  have hL : ∀ a b c : ℕ, a ≤ b → (a • B - c • B).card ≤ (b • B - c • B).card := fun a b c hab => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_nsmul]
    have hsub : ((a • B - c • B) + k • B) = (a • B + k • B) - c • B := by
      ext x; simp only [Finset.mem_add, Finset.mem_sub]
      constructor
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
        exact ⟨u + w, ⟨u, hu, w, hw, rfl⟩, v, hv, by abel⟩
      · rintro ⟨_, ⟨u, hu, w, hw, rfl⟩, v, hv, rfl⟩
        exact ⟨u - v, ⟨u, hu, v, hv, rfl⟩, w, hw, by abel⟩
    rw [← hsub]; exact card_le_card_add_right _ _ (nsmul_nonempty hB k)
  have hR : ∀ b c d : ℕ, c ≤ d → (b • B - c • B).card ≤ (b • B - d • B).card := fun b c d hcd => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcd
    rw [add_nsmul]
    have hsub : ((b • B - c • B) + (-(k • B))) = b • B - (c • B + k • B) := by
      ext x; simp only [Finset.mem_add, Finset.mem_sub]
      constructor
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
        rcases Finset.mem_neg.mp hw with ⟨y, hy, rfl⟩
        exact ⟨u, hu, v + y, ⟨v, hv, y, hy, rfl⟩, by abel⟩
      · rintro ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩
        exact ⟨u - v, ⟨u, hu, v, hv, rfl⟩, -w, Finset.mem_neg.mpr ⟨w, hw, rfl⟩, by abel⟩
    rw [← hsub]; exact card_le_card_add_right _ _ ((nsmul_nonempty hB k).neg)
  exact (hL m₁ m₂ n₁ hm).trans (hR m₂ n₁ n₂ hn)

lemma reduction_for_fixed_K {K C r : ℝ} (hC : 0 < C)
    (hbound : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty →
      ((A + B).card : ℝ) ≤ K * (A.card : ℝ) →
      ((A - B).card : ℝ) ≤ C * ((A + B).card : ℝ) ^ r)
    {θ c : ℝ} (hc : 0 < c)
    (hAB : ∀ n₀ : ℕ, ∃ A B : Finset ℤ,
      B.Nonempty ∧ n₀ ≤ A.card ∧
      ((A + B).card : ℝ) ≤ K * (A.card : ℝ) ∧
      c * ((A + B).card : ℝ) ^ θ ≤ ((A - B).card : ℝ)) : θ ≤ r := by
  by_contra hgt; push Not at hgt
  have hdiff : 0 < θ - r := sub_pos.mpr hgt
  have hpos : 0 < C / c := div_pos hC hc
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 1 ((C / c) ^ (1 / (θ - r))))
  have hn₀_gt1 : (1 : ℝ) < (n₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith
  have hn₀_pow : C / c < (n₀ : ℝ) ^ (θ - r) := by
    have hpow := Real.rpow_lt_rpow (by positivity) (lt_of_le_of_lt (le_max_right _ _) hn₀) hdiff
    rwa [← Real.rpow_mul (le_of_lt hpos), one_div_mul_cancel (ne_of_gt hdiff), Real.rpow_one] at hpow
  obtain ⟨A, B, hB, hAcard, hsmall, hlarge⟩ := hAB n₀
  have hA_ne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hA0; subst hA0
    have : (n₀ : ℝ) ≤ 0 := by exact_mod_cast hAcard
    linarith
  have hs_ge_A : (A.card : ℝ) ≤ ((A + B).card : ℝ) := by
    exact_mod_cast card_le_card_add_right A B hB
  have hn₀_le_s : (n₀ : ℝ) ≤ ((A + B).card : ℝ) :=
    le_trans (by exact_mod_cast hAcard) hs_ge_A
  have hs_pos : (0 : ℝ) < ((A + B).card : ℝ) := lt_of_lt_of_le hn₀_pos hn₀_le_s
  have hchain := le_trans hlarge (hbound A B hA_ne hB hsmall)
  have hpow_le : ((A + B).card : ℝ) ^ (θ - r) ≤ C / c := by
    rw [Real.rpow_sub hs_pos, div_le_div_iff₀ (Real.rpow_pos_of_pos hs_pos r) hc]
    linarith
  have hmono : (n₀ : ℝ) ^ (θ - r) ≤ ((A + B).card : ℝ) ^ (θ - r) :=
    Real.rpow_le_rpow (le_of_lt hn₀_pos) hn₀_le_s (le_of_lt hdiff)
  linarith

lemma packing_exists {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A D : Finset G) (hD : D.Nonempty) :
    ∃ T ⊆ A,
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint ({t₁} + D) ({t₂} + D)) ∧
      (∀ a ∈ A, ∃ t ∈ T, a - t ∈ D - D) := by
  let P := A.powerset.filter (fun T => ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint ({t₁} + D) ({t₂} + D))
  have hP_ne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset A, fun t₁ ht₁ => absurd ht₁ (Finset.notMem_empty _)⟩⟩
  obtain ⟨T, hTP, hTmax⟩ := Finset.exists_max_image P Finset.card hP_ne
  rcases Finset.mem_filter.mp hTP with ⟨hTA_pow, hTdisj⟩
  refine ⟨T, Finset.mem_powerset.mp hTA_pow, hTdisj, fun a ha => ?_⟩
  by_cases haT : a ∈ T
  · obtain ⟨d, hd⟩ := hD
    exact ⟨a, haT, by rw [sub_self]; exact Finset.mem_sub.mpr ⟨d, hd, d, hd, sub_self d⟩⟩
  · by_contra hno; push Not at hno
    have hdisj_a : ∀ t ∈ T, Disjoint ({a} + D) ({t} + D) := fun t ht => by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_add.mp hx1 with ⟨a', ha', d₁, hd₁, rfl⟩
      rcases Finset.mem_add.mp hx2 with ⟨t', ht', d₂, hd₂, heq⟩
      rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp ht'] at heq
      have hsub : a - t = d₂ - d₁ := by
        calc a - t = (a + d₁) - d₁ - t := by abel
          _ = (t + d₂) - d₁ - t := by rw [heq.symm]
          _ = d₂ - d₁ := by abel
      exact hno t ht (hsub ▸ Finset.mem_sub.mpr ⟨d₂, hd₂, d₁, hd₁, rfl⟩)
    have hInsP : insert a T ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset ha (Finset.mem_powerset.mp hTA_pow)), ?_⟩
      intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_insert.mp ht₁ with rfl | ht₁' <;>
      rcases Finset.mem_insert.mp ht₂ with rfl | ht₂'
      · exact absurd rfl hne
      · exact hdisj_a t₂ ht₂'
      · exact (hdisj_a t₁ ht₁').symm
      · exact hTdisj t₁ ht₁' t₂ ht₂' hne
    have hcard_le := hTmax (insert a T) hInsP
    rw [Finset.card_insert_of_notMem haT] at hcard_le; omega

private lemma localisation_double_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B D T : Finset G) (assign : G → G)
    (hTdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint ({t₁} + D) ({t₂} + D))
    (hassign : ∀ a ∈ A, assign a ∈ T ∧ a - assign a ∈ D - D) :
    (D.card : ℝ) * (∑ t ∈ T, (((A.filter (fun a => assign a = t)) + B).card : ℝ)) ≤
      ((A + B).card : ℝ) * ((D - D + D - B).card : ℝ) := by
  let piece := fun t => A.filter (fun a => assign a = t)
  set M := D - D + D - B
  have hpiece_sub : ∀ t, piece t ⊆ A := fun t => Finset.filter_subset _ A
  have hnat : D.card * (∑ t ∈ T, (piece t + B).card) ≤ (A + B).card * M.card := by
    let Tw := fun w => T.filter (fun t => w ∈ piece t + B)
    have hswap : ∑ t ∈ T, (piece t + B).card = ∑ w ∈ A + B, (Tw w).card := by
      calc ∑ t ∈ T, (piece t + B).card
          = ∑ t ∈ T, ((A + B).filter (fun w => w ∈ piece t + B)).card :=
            Finset.sum_congr rfl fun t _ => by
              rw [Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.add_subset_add_right (hpiece_sub t))]
        _ = ∑ t ∈ T, ∑ w ∈ A + B, if w ∈ piece t + B then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun t _ => Finset.card_filter _ _
        _ = ∑ w ∈ A + B, ∑ t ∈ T, if w ∈ piece t + B then (1 : ℕ) else 0 := Finset.sum_comm
        _ = ∑ w ∈ A + B, (Tw w).card := Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ w ∈ A + B, D.card * (Tw w).card ≤ M.card := fun w _ => by
      let S := Tw w
      have hS_sub : S ⊆ T := Finset.filter_subset _ T
      have hS_mem : ∀ t ∈ S, w ∈ piece t + B := fun t ht => (Finset.mem_filter.mp ht).2
      have hinj : Set.InjOn (fun p : G × G => p.1 + p.2) (S ×ˢ D : Finset (G × G)) := by
        intro ⟨t₁, d₁⟩ h₁ ⟨t₂, d₂⟩ h₂ heq
        dsimp only at heq
        rcases Finset.mem_product.mp h₁ with ⟨ht₁, hd₁⟩
        rcases Finset.mem_product.mp h₂ with ⟨ht₂, hd₂⟩
        have ht_eq : t₁ = t₂ := by
          by_contra hne
          have hdisj := hTdisj t₁ (hS_sub ht₁) t₂ (hS_sub ht₂) hne
          have h1 : t₁ + d₁ ∈ {t₁} + D := Finset.mem_add.mpr ⟨t₁, Finset.mem_singleton_self _, d₁, hd₁, rfl⟩
          have h2 : t₁ + d₁ ∈ {t₂} + D := by
            rw [heq]
            exact Finset.mem_add.mpr ⟨t₂, Finset.mem_singleton_self _, d₂, hd₂, rfl⟩
          exact Finset.disjoint_left.mp hdisj h1 h2
        subst ht_eq; exact Prod.ext rfl (add_left_cancel heq)
      have hmaps : (S ×ˢ D).image (fun p : G × G => p.1 + p.2) ⊆ M.image (fun m => w + m) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨t, d⟩, htd, rfl⟩
        rcases Finset.mem_product.mp htd with ⟨ht, hd⟩
        rcases Finset.mem_add.mp (hS_mem t ht) with ⟨a, ha, b, hb, hwa⟩
        rcases Finset.mem_filter.mp ha with ⟨haA, hat⟩
        rcases Finset.mem_sub.mp (hassign a haA).2 with ⟨y, hy, z, hz, hyz⟩
        refine Finset.mem_image.mpr ⟨(z - y + d) - b, Finset.mem_sub.mpr ⟨z - y + d,
          Finset.mem_add.mpr ⟨z - y, Finset.mem_sub.mpr ⟨z, hz, y, hy, rfl⟩, d, hd, rfl⟩, b, hb, rfl⟩, ?_⟩
        have h1 : t = a + z - y := by
          calc t = assign a := hat.symm
            _ = a - (a - assign a) := by abel
            _ = a - (y - z) := by rw [← hyz]
            _ = a + z - y := by abel
        change w + ((z - y + d) - b) = t + d; rw [h1, ← hwa]; abel
      calc D.card * S.card = (S ×ˢ D).card := by rw [Finset.card_product, mul_comm]
        _ = ((S ×ˢ D).image (fun p : G × G => p.1 + p.2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (M.image (fun m => w + m)).card := Finset.card_le_card hmaps
        _ = M.card := Finset.card_image_of_injective M (add_right_injective w)
    calc ∑ w ∈ A + B, D.card * (Tw w).card ≤ ∑ _w ∈ A + B, M.card := Finset.sum_le_sum hterm
      _ = (A + B).card * M.card := by rw [Finset.sum_const, smul_eq_mul]
  exact_mod_cast hnat

lemma localisation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B D : Finset G) (hD : D.Nonempty) {lam : ℝ} (hlam : 1 ≤ lam)
    (hpair : ∀ X ⊆ A, ((X - B).card : ℝ) ≤ ((X + B).card : ℝ) ^ lam) :
    ((A - B).card : ℝ) * (D.card : ℝ) ≤
      ((D - D - B).card : ℝ) ^ (1 - 1 / lam) * ((A + B).card : ℝ) *
        ((D - D + D - B).card : ℝ) := by
  obtain ⟨T, _, hTdisj, hTcov⟩ := packing_exists A D hD
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨assign, hassign⟩ : ∃ f : G → G, ∀ a ∈ A, f a ∈ T ∧ a - f a ∈ D - D :=
    ⟨fun a => if h : ∃ t ∈ T, a - t ∈ D - D then Classical.choose h else a,
     fun a ha => by
       dsimp only; split_ifs with h
       · exact Classical.choose_spec h
       · exact absurd (hTcov a ha) h⟩
  let piece := fun t => A.filter (fun a => assign a = t)
  have hdiff_le : ((A - B).card : ℝ) ≤ ∑ t ∈ T, ((piece t - B).card : ℝ) := by
    have hcov : A - B ⊆ T.biUnion (fun t => piece t - B) := fun z hz => by
      rcases Finset.mem_sub.mp hz with ⟨a, ha, b, hb, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨assign a, (hassign a ha).1,
        Finset.mem_sub.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, b, hb, rfl⟩⟩
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hpiece : ∀ t ∈ T,
      ((piece t - B).card : ℝ) ≤ ((D - D - B).card : ℝ) ^ (1 - 1 / lam) * ((piece t + B).card : ℝ) :=
    fun t _ => by
      let x := ((piece t - B).card : ℝ)
      let U := ((D - D - B).card : ℝ)
      let v := ((piece t + B).card : ℝ)
      have hxU : x ≤ U := by
        have hsub : piece t - B ⊆ ({t} + (D - D - B)) := fun z hz => by
          rcases Finset.mem_sub.mp hz with ⟨a, ha, b, hb, rfl⟩
          rcases Finset.mem_filter.mp ha with ⟨haA, rfl⟩
          refine Finset.mem_add.mpr ⟨assign a, Finset.mem_singleton_self _,
            (a - assign a) - b, Finset.mem_sub.mpr ⟨a - assign a, (hassign a haA).2, b, hb, rfl⟩, ?_⟩
          abel
        have hcard : (piece t - B).card ≤ (D - D - B).card :=
          (Finset.card_le_card hsub).trans_eq (card_singleton_add t (D - D - B))
        exact Nat.cast_le.mpr hcard
      rcases eq_or_lt_of_le (Nat.cast_nonneg _ : 0 ≤ x) with hx0 | hx_pos
      · rw [← hx0]; positivity
      · have hexp1 : 0 ≤ 1 - 1 / lam := by
          have : 1 / lam ≤ 1 := by rw [div_le_one hlam_pos]; exact hlam
          linarith
        have h1 : x ^ (1 - 1 / lam) ≤ U ^ (1 - 1 / lam) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hxU hexp1
        have h2 : x ^ (1 / lam) ≤ v := by
          have hstep := Real.rpow_le_rpow (Nat.cast_nonneg _)
            (hpair (piece t) (Finset.filter_subset _ A)) (by positivity : 0 ≤ 1 / lam)
          rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (ne_of_gt hlam_pos),
            Real.rpow_one] at hstep
        have hprod : x = x ^ (1 - 1 / lam) * x ^ (1 / lam) := by
          rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
        change x ≤ U ^ (1 - 1 / lam) * v
        rw [hprod]
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdouble := localisation_double_count A B D T assign hTdisj hassign
  have h12 : ((A - B).card : ℝ) ≤
      ((D - D - B).card : ℝ) ^ (1 - 1 / lam) * (∑ t ∈ T, ((piece t + B).card : ℝ)) := by
    calc ((A - B).card : ℝ) ≤ ∑ t ∈ T, ((piece t - B).card : ℝ) := hdiff_le
      _ ≤ ∑ t ∈ T, (((D - D - B).card : ℝ) ^ (1 - 1 / lam) * ((piece t + B).card : ℝ)) :=
          Finset.sum_le_sum hpiece
      _ = ((D - D - B).card : ℝ) ^ (1 - 1 / lam) * (∑ t ∈ T, ((piece t + B).card : ℝ)) := by
          rw [Finset.mul_sum]
  have hU_nn : 0 ≤ ((D - D - B).card : ℝ) ^ (1 - 1 / lam) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc ((A - B).card : ℝ) * (D.card : ℝ)
      ≤ (((D - D - B).card : ℝ) ^ (1 - 1 / lam) * (∑ t ∈ T, ((piece t + B).card : ℝ))) *
          (D.card : ℝ) := mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)
    _ = ((D - D - B).card : ℝ) ^ (1 - 1 / lam) *
          ((D.card : ℝ) * (∑ t ∈ T, ((piece t + B).card : ℝ))) := by ring
    _ ≤ ((D - D - B).card : ℝ) ^ (1 - 1 / lam) *
          (((A + B).card : ℝ) * ((D - D + D - B).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hdouble hU_nn
    _ = ((D - D - B).card : ℝ) ^ (1 - 1 / lam) * ((A + B).card : ℝ) *
          ((D - D + D - B).card : ℝ) := by ring

end C3aGHR
