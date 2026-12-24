module

public import C3eDual.FiniteCounting
public import C3eDual.Semigroup72
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section

namespace C3eDual

open scoped Pointwise BigOperators


def S0 : Finset ℕ := (Finset.range (paramU + 1)).filter fun n => isGap n = false

theorem S0_def : S0 = (Finset.range (paramU + 1)).filter fun n => isGap n = false := by rfl

def S0Sum : Finset ℕ := S0 + S0

theorem S0Sum_def : S0Sum = S0 + S0 := by rfl

theorem zero_mem_S0 : 0 ∈ S0 := by
  rw [S0_def, paramU_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, by rw [isGap_def]; decide⟩

theorem mem_S0Sum_iff (n : ℕ) : n ∈ S0Sum ↔ n ≤ 2 * paramU ∧ isGap n = false := by
  rw [S0Sum_def, Finset.mem_add]
  simp only [S0_def, Finset.mem_filter, Finset.mem_range, paramU_def]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl⟩
    exact ⟨by omega, isGap_add_false ha2 hb2⟩
  · rintro ⟨hn1, hn2⟩
    by_cases hle : n ≤ 250
    · exact ⟨n, ⟨by omega, hn2⟩, 0, ⟨by omega, by rw [isGap_def]; decide⟩, by omega⟩
    · by_cases hmid : n ≤ 262
      · exact ⟨238, ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩,
          n - 238, ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩, by omega⟩
      · exact ⟨250, ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩,
          n - 250, ⟨by omega, isGap_false_of_ge_twelve (by omega)⟩, by omega⟩

theorem S0_add_S0_eq : S0 + S0 = S0Sum := S0Sum_def.symm

def M1 : Finset ℤ :=
  Finset.image₂ (fun s t : ℕ => (paramA1 : ℤ) * (s : ℤ) + (paramB1 : ℤ) * (t : ℤ)) S0 S0

theorem M1_def : M1 =
    Finset.image₂ (fun s t : ℕ => (paramA1 : ℤ) * (s : ℤ) + (paramB1 : ℤ) * (t : ℤ)) S0 S0 := by rfl

theorem zero_mem_M1 : (0 : ℤ) ∈ M1 := by
  rw [M1_def]
  exact Finset.mem_image₂.mpr ⟨0, zero_mem_S0, 0, zero_mem_S0, by simp⟩

theorem M1_bounds {x : ℤ} (hx : x ∈ M1) : 0 ≤ x ∧ x ≤ 35750 := by
  rw [M1_def] at hx
  rcases Finset.mem_image₂.mp hx with ⟨s, hs, t, ht, rfl⟩
  rw [S0_def, Finset.mem_filter, Finset.mem_range, paramU_def] at hs ht
  rw [paramA1_def, paramB1_def]
  omega

theorem M1_add_M1_eq : M1 + M1 =
    Finset.image₂ (fun s t : ℕ => (paramA1 : ℤ) * (s : ℤ) + (paramB1 : ℤ) * (t : ℤ)) S0Sum S0Sum := by
  rw [← S0_add_S0_eq]
  ext z
  simp only [Finset.mem_add, Finset.mem_image₂, M1_def]
  constructor
  · rintro ⟨_, ⟨s1, hs1, t1, ht1, rfl⟩, _, ⟨s2, hs2, t2, ht2, rfl⟩, rfl⟩
    refine ⟨s1 + s2, ⟨s1, hs1, s2, hs2, rfl⟩, t1 + t2, ⟨t1, ht1, t2, ht2, rfl⟩, ?_⟩
    push_cast; ring
  · rintro ⟨_, ⟨s1, hs1, s2, hs2, rfl⟩, _, ⟨t1, ht1, t2, ht2, rfl⟩, rfl⟩
    refine ⟨(paramA1 : ℤ) * s1 + (paramB1 : ℤ) * t1, ⟨s1, hs1, t1, ht1, rfl⟩,
      (paramA1 : ℤ) * s2 + (paramB1 : ℤ) * t2, ⟨s2, hs2, t2, ht2, rfl⟩, ?_⟩
    push_cast; ring

noncomputable def cM1Nat (x : ℤ) : ℕ :=
  let reps := (S0 ×ˢ S0).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 = x
  if h : reps.Nonempty then
    (reps.image fun p => paramW1 * p.1 + paramW2 * p.2).min' (h.image _)
  else 0

theorem cM1Nat_le {s t : ℕ} (hs : s ∈ S0) (ht : t ∈ S0) :
    cM1Nat ((paramA1 : ℤ) * s + (paramB1 : ℤ) * t) ≤ paramW1 * s + paramW2 * t := by
  dsimp only [cM1Nat]
  have hmem : (s, t) ∈ (S0 ×ˢ S0).filter (fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 =
      (paramA1 : ℤ) * s + (paramB1 : ℤ) * t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩
  have hne : ((S0 ×ˢ S0).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 =
      (paramA1 : ℤ) * s + (paramB1 : ℤ) * t).Nonempty := ⟨(s, t), hmem⟩
  simp only [hne, dite_true]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(s, t), hmem, rfl⟩)

theorem cM1Nat_witness {x : ℤ} (hx : x ∈ M1) :
    ∃ s t : ℕ, s ∈ S0 ∧ t ∈ S0 ∧
      (paramA1 : ℤ) * s + (paramB1 : ℤ) * t = x ∧ paramW1 * s + paramW2 * t = cM1Nat x := by
  rw [M1_def] at hx
  rcases Finset.mem_image₂.mp hx with ⟨s0, hs0, t0, ht0, hst⟩
  have hne : ((S0 ×ˢ S0).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 = x).Nonempty :=
    ⟨(s0, t0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs0, ht0⟩, hst⟩⟩
  have hmin := Finset.min'_mem
    (((S0 ×ˢ S0).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 = x).image
      fun p => paramW1 * p.1 + paramW2 * p.2) (hne.image _)
  rcases Finset.mem_image.mp hmin with ⟨⟨s, t⟩, hp, hcost⟩
  rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
  rcases Finset.mem_product.mp hprod with ⟨hs, ht⟩
  refine ⟨s, t, hs, ht, heq, ?_⟩
  dsimp only [cM1Nat]; simp only [hne, dite_true]; exact hcost

theorem cM1Nat_zero : cM1Nat 0 = 0 := by
  have hle := cM1Nat_le zero_mem_S0 zero_mem_S0
  simp at hle
  exact hle

noncomputable def cS1Nat (s : ℤ) : ℕ :=
  let reps := (S0Sum ×ˢ S0Sum).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 = s
  if h : reps.Nonempty then
    (reps.image fun p => paramW1 * p.1 + paramW2 * p.2).min' (h.image _)
  else 0

theorem cS1Nat_le {u v : ℕ} (hu : u ∈ S0Sum) (hv : v ∈ S0Sum) :
    cS1Nat ((paramA1 : ℤ) * u + (paramB1 : ℤ) * v) ≤ paramW1 * u + paramW2 * v := by
  dsimp only [cS1Nat]
  have hmem : (u, v) ∈ (S0Sum ×ˢ S0Sum).filter (fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 =
      (paramA1 : ℤ) * u + (paramB1 : ℤ) * v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have hne : ((S0Sum ×ˢ S0Sum).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 =
      (paramA1 : ℤ) * u + (paramB1 : ℤ) * v).Nonempty := ⟨(u, v), hmem⟩
  simp only [hne, dite_true]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩)

theorem cS1Nat_witness {s : ℤ} (hs : s ∈ M1 + M1) :
    ∃ u v : ℕ, u ∈ S0Sum ∧ v ∈ S0Sum ∧
      (paramA1 : ℤ) * u + (paramB1 : ℤ) * v = s ∧ paramW1 * u + paramW2 * v = cS1Nat s := by
  rw [M1_add_M1_eq] at hs
  rcases Finset.mem_image₂.mp hs with ⟨u0, hu0, v0, hv0, huv⟩
  have hne : ((S0Sum ×ˢ S0Sum).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 = s).Nonempty :=
    ⟨(u0, v0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu0, hv0⟩, huv⟩⟩
  have hmin := Finset.min'_mem
    (((S0Sum ×ˢ S0Sum).filter fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2 = s).image
      fun p => paramW1 * p.1 + paramW2 * p.2) (hne.image _)
  rcases Finset.mem_image.mp hmin with ⟨⟨u, v⟩, hp, hcost⟩
  rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
  rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
  refine ⟨u, v, hu, hv, heq, ?_⟩
  dsimp only [cS1Nat]; simp only [hne, dite_true]; exact hcost

theorem cS1Nat_add_le {a b : ℤ} (ha : a ∈ M1) (hb : b ∈ M1) :
    cS1Nat (a + b) ≤ cM1Nat a + cM1Nat b := by
  rcases cM1Nat_witness ha with ⟨s1, t1, hs1, ht1, ha_eq, hca⟩
  rcases cM1Nat_witness hb with ⟨s2, t2, hs2, ht2, hb_eq, hcb⟩
  have hs : s1 + s2 ∈ S0Sum := by rw [← S0_add_S0_eq]; exact Finset.add_mem_add hs1 hs2
  have ht : t1 + t2 ∈ S0Sum := by rw [← S0_add_S0_eq]; exact Finset.add_mem_add ht1 ht2
  have hab : (paramA1 : ℤ) * (s1 + s2 : ℕ) + (paramB1 : ℤ) * (t1 + t2 : ℕ) = a + b := by
    rw [← ha_eq, ← hb_eq]; push_cast; ring
  have hle := cS1Nat_le hs ht
  rw [hab] at hle
  have hmul : paramW1 * (s1 + s2) + paramW2 * (t1 + t2) =
      (paramW1 * s1 + paramW2 * t1) + (paramW1 * s2 + paramW2 * t2) := by ring
  omega

theorem cS1Nat_canonical_eq {r q : ℕ} (hr : r < 72) (hq : q ∈ S0Sum) :
    cS1Nat ((paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * q) = paramW1 * s1Star r + paramW2 * q := by
  have hr_mem : s1Star r ∈ S0Sum := by
    rw [mem_S0Sum_iff, paramU_def]
    refine ⟨?_, isGap_s1Star_false hr⟩
    rw [s1Star_def]; split_ifs <;> omega
  have hmem : (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * q ∈ M1 + M1 := by
    rw [M1_add_M1_eq]
    exact Finset.mem_image₂.mpr ⟨s1Star r, hr_mem, q, hq, rfl⟩
  refine le_antisymm (cS1Nat_le hr_mem hq) ?_
  rcases cS1Nat_witness hmem with ⟨u, v, hu, hv, huv, hcost⟩
  rw [mem_S0Sum_iff] at hu hv
  rcases s1_canonical_lower_bound hu.2 hv.2 with ⟨q', _, hval, hle⟩
  have heq_nat : paramA1 * s1Star (u % 72) + paramB1 * q' = paramA1 * s1Star r + paramB1 * q := by
    have : ((paramA1 * u + paramB1 * v : ℕ) : ℤ) = ((paramA1 * s1Star r + paramB1 * q : ℕ) : ℤ) := by
      push_cast; exact huv
    have hnat : paramA1 * u + paramB1 * v = paramA1 * s1Star r + paramB1 * q := by exact_mod_cast this
    omega
  have huniq := s1_canonical_unique (Nat.mod_lt u (by omega)) hr heq_nat
  rw [huniq.1, huniq.2] at hle
  omega

noncomputable def cD1Nat (d : ℤ) : ℕ :=
  let reps := (M1 ×ˢ M1).filter fun p => p.1 - p.2 = d
  if h : reps.Nonempty then
    (reps.image fun p => cM1Nat p.1 + cM1Nat p.2).min' (h.image _)
  else 0

theorem cD1Nat_witness {d : ℤ} (hd : d ∈ M1 - M1) :
    ∃ a b : ℤ, a ∈ M1 ∧ b ∈ M1 ∧ a - b = d ∧ cM1Nat a + cM1Nat b = cD1Nat d := by
  rcases Finset.mem_sub.mp hd with ⟨a0, ha0, b0, hb0, hab⟩
  have hne : ((M1 ×ˢ M1).filter fun p => p.1 - p.2 = d).Nonempty :=
    ⟨(a0, b0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha0, hb0⟩, hab⟩⟩
  have hmin := Finset.min'_mem
    (((M1 ×ˢ M1).filter fun p => p.1 - p.2 = d).image fun p => cM1Nat p.1 + cM1Nat p.2) (hne.image _)
  rcases Finset.mem_image.mp hmin with ⟨⟨a, b⟩, hp, hcost⟩
  rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
  rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
  refine ⟨a, b, ha, hb, heq, ?_⟩
  dsimp only [cD1Nat]; simp only [hne, dite_true]; exact hcost

theorem cD1Nat_ge_k1Inf {d : ℤ} (hd : d ∈ M1 - M1) :
    ∃ d1 d2 : ℤ, d1.natAbs ≤ paramU ∧ d2.natAbs ≤ paramU ∧
      (paramA1 : ℤ) * d1 + (paramB1 : ℤ) * d2 = d ∧
      paramW1 * k1Inf d1 + paramW2 * k1Inf d2 ≤ cD1Nat d := by
  rcases cD1Nat_witness hd with ⟨a, b, ha, hb, hab, hcost⟩
  rcases cM1Nat_witness ha with ⟨s1, t1, hs1, ht1, ha_eq, hca⟩
  rcases cM1Nat_witness hb with ⟨s2, t2, hs2, ht2, hb_eq, hcb⟩
  rw [S0_def, Finset.mem_filter, Finset.mem_range] at hs1 ht1 hs2 ht2
  refine ⟨(s1 : ℤ) - s2, (t1 : ℤ) - t2, by omega, by omega, ?_, ?_⟩
  · rw [← hab, ← ha_eq, ← hb_eq]; ring
  · have h1 := k1Inf_le_add hs1.2 hs2.2
    have h2 := k1Inf_le_add ht1.2 ht2.2
    nlinarith

theorem cD1Nat_le_k1Inf {d1 d2 : ℤ} (h1 : d1.natAbs ≤ paramU) (h2 : d2.natAbs ≤ paramU) :
    (paramA1 : ℤ) * d1 + (paramB1 : ℤ) * d2 ∈ M1 - M1 ∧
    cD1Nat ((paramA1 : ℤ) * d1 + (paramB1 : ℤ) * d2) ≤ paramW1 * k1Inf d1 + paramW2 * k1Inf d2 := by
  have hU15 : 15 ≤ paramU := by rw [paramU_def]; omega
  rcases k1Inf_attained hU15 h1 with ⟨s1, s2, hs1U, hs2U, hs1g, hs2g, hsd, hsk⟩
  rcases k1Inf_attained hU15 h2 with ⟨t1, t2, ht1U, ht2U, ht1g, ht2g, htd, htk⟩
  have hs1 : s1 ∈ S0 := by rw [S0_def, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hs1g⟩
  have hs2 : s2 ∈ S0 := by rw [S0_def, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hs2g⟩
  have ht1 : t1 ∈ S0 := by rw [S0_def, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, ht1g⟩
  have ht2 : t2 ∈ S0 := by rw [S0_def, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, ht2g⟩
  let a : ℤ := (paramA1 : ℤ) * s1 + (paramB1 : ℤ) * t1
  let b : ℤ := (paramA1 : ℤ) * s2 + (paramB1 : ℤ) * t2
  have ha : a ∈ M1 := by rw [M1_def]; exact Finset.mem_image₂.mpr ⟨s1, hs1, t1, ht1, rfl⟩
  have hb : b ∈ M1 := by rw [M1_def]; exact Finset.mem_image₂.mpr ⟨s2, hs2, t2, ht2, rfl⟩
  have hab : a - b = (paramA1 : ℤ) * d1 + (paramB1 : ℤ) * d2 := by
    dsimp only [a, b]; rw [← hsd, ← htd]; ring
  refine ⟨hab ▸ Finset.sub_mem_sub ha hb, ?_⟩
  dsimp only [cD1Nat]
  have hmem : (a, b) ∈ (M1 ×ˢ M1).filter fun p => p.1 - p.2 = (paramA1 : ℤ) * d1 + (paramB1 : ℤ) * d2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
  have hne : ((M1 ×ˢ M1).filter fun p => p.1 - p.2 = (paramA1 : ℤ) * d1 + (paramB1 : ℤ) * d2).Nonempty :=
    ⟨(a, b), hmem⟩
  simp only [hne, dite_true]
  have hle_min : (((M1 ×ˢ M1).filter fun p => p.1 - p.2 = (paramA1 : ℤ) * d1 + (paramB1 : ℤ) * d2).image
      fun p => cM1Nat p.1 + cM1Nat p.2).min' (hne.image _) ≤ cM1Nat a + cM1Nat b :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
  have hca := cM1Nat_le hs1 ht1
  have hcb := cM1Nat_le hs2 ht2
  have hsum : paramW1 * (s1 + s2) + paramW2 * (t1 + t2) = paramW1 * k1Inf d1 + paramW2 * k1Inf d2 := by
    rw [hsk, htk]
  nlinarith


def M2 : Finset ℤ :=
  (Fintype.piFinset fun _ : Fin paramL => M1).image (geomProj paramA paramB paramL)

theorem M2_def : M2 =
    (Fintype.piFinset fun _ : Fin paramL => M1).image (geomProj paramA paramB paramL) := by rfl

theorem geomProj_add {A B L : ℕ} (x y : Fin L → ℤ) :
    geomProj A B L (fun i => x i + y i) = geomProj A B L x + geomProj A B L y := by
  simp only [geomProj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem geomProj_sub {A B L : ℕ} (x y : Fin L → ℤ) :
    geomProj A B L (fun i => x i - y i) = geomProj A B L x - geomProj A B L y := by
  simp only [geomProj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem zero_mem_M2 : (0 : ℤ) ∈ M2 := by
  rw [M2_def]
  refine Finset.mem_image.mpr ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun _ => zero_mem_M1, ?_⟩
  simp [geomProj_def]

def B2Max : ℤ := (paramL : ℤ) * ((paramB : ℤ) ^ paramL) * 35750

theorem B2Max_def : B2Max = (paramL : ℤ) * ((paramB : ℤ) ^ paramL) * 35750 := by rfl

theorem M2_bounds {z : ℤ} (hz : z ∈ M2) : 0 ≤ z ∧ z ≤ B2Max := by
  rw [M2_def] at hz
  rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
  rw [geomProj_def, B2Max_def]
  have hAB : (paramA : ℤ) ≤ (paramB : ℤ) := by rw [paramA_def, paramB_def]; omega
  have hA0 : (0 : ℤ) ≤ (paramA : ℤ) := by positivity
  have hB0 : (0 : ℤ) ≤ (paramB : ℤ) := by positivity
  have hB1 : (1 : ℤ) ≤ (paramB : ℤ) := by rw [paramB_def]; omega
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    have hxi := (M1_bounds (Fintype.mem_piFinset.mp hx i)).1
    rw [geomWeight_def]
    exact mul_nonneg (mul_nonneg (pow_nonneg hA0 _) (pow_nonneg hB0 _)) hxi
  · calc ∑ i : Fin paramL, geomWeight paramA paramB paramL i.val * x i
        ≤ ∑ _i : Fin paramL, ((paramB : ℤ) ^ paramL) * 35750 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hxi := M1_bounds (Fintype.mem_piFinset.mp hx i)
          rw [geomWeight_def]
          have hw_le : (paramA : ℤ) ^ (paramL - 1 - i.val) * (paramB : ℤ) ^ i.val ≤ (paramB : ℤ) ^ paramL := by
            calc (paramA : ℤ) ^ (paramL - 1 - i.val) * (paramB : ℤ) ^ i.val
                ≤ (paramB : ℤ) ^ (paramL - 1 - i.val) * (paramB : ℤ) ^ i.val :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hAB _) (pow_nonneg hB0 _)
              _ = (paramB : ℤ) ^ (paramL - 1 - i.val + i.val) := (pow_add _ _ _).symm
              _ ≤ (paramB : ℤ) ^ paramL := pow_le_pow_right₀ hB1 (by omega)
          have hw_nn : 0 ≤ (paramA : ℤ) ^ (paramL - 1 - i.val) * (paramB : ℤ) ^ i.val :=
            mul_nonneg (pow_nonneg hA0 _) (pow_nonneg hB0 _)
          nlinarith
      _ = (paramL : ℤ) * ((paramB : ℤ) ^ paramL) * 35750 := by
          simp [Finset.sum_const]; ring

noncomputable def cM2Nat (z : ℤ) : ℕ :=
  let reps := (Fintype.piFinset fun _ : Fin paramL => M1).filter fun x => geomProj paramA paramB paramL x = z
  if h : reps.Nonempty then
    (reps.image fun x => ∑ i : Fin paramL, cM1Nat (x i)).min' (h.image _)
  else 0

noncomputable def cS2Nat (s : ℤ) : ℕ :=
  let reps := (Fintype.piFinset fun _ : Fin paramL => M1 + M1).filter fun y => geomProj paramA paramB paramL y = s
  if h : reps.Nonempty then
    (reps.image fun y => ∑ i : Fin paramL, cS1Nat (y i)).min' (h.image _)
  else 0

noncomputable def cD2Nat (d : ℤ) : ℕ :=
  let reps := (M2 ×ˢ M2).filter fun p => p.1 - p.2 = d
  if h : reps.Nonempty then
    (reps.image fun p => cM2Nat p.1 + cM2Nat p.2).min' (h.image _)
  else 0

theorem cM2Nat_le {x : Fin paramL → ℤ} (hx : x ∈ Fintype.piFinset fun _ : Fin paramL => M1) :
    cM2Nat (geomProj paramA paramB paramL x) ≤ ∑ i : Fin paramL, cM1Nat (x i) := by
  dsimp only [cM2Nat]
  have hmem : x ∈ (Fintype.piFinset fun _ : Fin paramL => M1).filter fun y =>
      geomProj paramA paramB paramL y = geomProj paramA paramB paramL x :=
    Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hne : ((Fintype.piFinset fun _ : Fin paramL => M1).filter fun y =>
      geomProj paramA paramB paramL y = geomProj paramA paramB paramL x).Nonempty := ⟨x, hmem⟩
  simp only [hne, dite_true]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hmem, rfl⟩)

theorem cM2Nat_witness {z : ℤ} (hz : z ∈ M2) :
    ∃ x ∈ Fintype.piFinset (fun _ : Fin paramL => M1),
      geomProj paramA paramB paramL x = z ∧ (∑ i : Fin paramL, cM1Nat (x i)) = cM2Nat z := by
  rw [M2_def] at hz
  rcases Finset.mem_image.mp hz with ⟨x0, hx0, hx0eq⟩
  have hne : ((Fintype.piFinset fun _ : Fin paramL => M1).filter fun x =>
      geomProj paramA paramB paramL x = z).Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, hx0eq⟩⟩
  have hmin := Finset.min'_mem
    (((Fintype.piFinset fun _ : Fin paramL => M1).filter fun x =>
      geomProj paramA paramB paramL x = z).image fun x => ∑ i : Fin paramL, cM1Nat (x i)) (hne.image _)
  rcases Finset.mem_image.mp hmin with ⟨x, hx, hcost⟩
  rcases Finset.mem_filter.mp hx with ⟨hxM, hxeq⟩
  refine ⟨x, hxM, hxeq, ?_⟩
  dsimp only [cM2Nat]; simp only [hne, dite_true]; exact hcost

theorem cS2Nat_le {y : Fin paramL → ℤ} (hy : y ∈ Fintype.piFinset fun _ : Fin paramL => M1 + M1) :
    cS2Nat (geomProj paramA paramB paramL y) ≤ ∑ i : Fin paramL, cS1Nat (y i) := by
  dsimp only [cS2Nat]
  have hmem : y ∈ (Fintype.piFinset fun _ : Fin paramL => M1 + M1).filter fun w =>
      geomProj paramA paramB paramL w = geomProj paramA paramB paramL y :=
    Finset.mem_filter.mpr ⟨hy, rfl⟩
  have hne : ((Fintype.piFinset fun _ : Fin paramL => M1 + M1).filter fun w =>
      geomProj paramA paramB paramL w = geomProj paramA paramB paramL y).Nonempty := ⟨y, hmem⟩
  simp only [hne, dite_true]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y, hmem, rfl⟩)

theorem cS2Nat_witness {s : ℤ} (hs : s ∈ M2 + M2) :
    ∃ y ∈ Fintype.piFinset (fun _ : Fin paramL => M1 + M1),
      geomProj paramA paramB paramL y = s ∧ (∑ i : Fin paramL, cS1Nat (y i)) = cS2Nat s := by
  rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
  rw [M2_def] at ha hb
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y0, hy0, rfl⟩
  have hxy : (fun i => x i + y0 i) ∈ Fintype.piFinset (fun _ : Fin paramL => M1 + M1) :=
    Fintype.mem_piFinset.mpr fun i =>
      Finset.add_mem_add (Fintype.mem_piFinset.mp hx i) (Fintype.mem_piFinset.mp hy0 i)
  have hne : ((Fintype.piFinset fun _ : Fin paramL => M1 + M1).filter fun y =>
      geomProj paramA paramB paramL y = geomProj paramA paramB paramL x + geomProj paramA paramB paramL y0).Nonempty :=
    ⟨fun i => x i + y0 i, Finset.mem_filter.mpr ⟨hxy, geomProj_add x y0⟩⟩
  have hmin := Finset.min'_mem
    (((Fintype.piFinset fun _ : Fin paramL => M1 + M1).filter fun y =>
      geomProj paramA paramB paramL y = geomProj paramA paramB paramL x + geomProj paramA paramB paramL y0).image
      fun y => ∑ i : Fin paramL, cS1Nat (y i)) (hne.image _)
  rcases Finset.mem_image.mp hmin with ⟨y, hy, hcost⟩
  rcases Finset.mem_filter.mp hy with ⟨hyM, hyeq⟩
  refine ⟨y, hyM, hyeq, ?_⟩
  dsimp only [cS2Nat]; simp only [hne, dite_true]; exact hcost

theorem cD2Nat_witness {d : ℤ} (hd : d ∈ M2 - M2) :
    ∃ a ∈ M2, ∃ b ∈ M2, a - b = d ∧ cM2Nat a + cM2Nat b = cD2Nat d := by
  rcases Finset.mem_sub.mp hd with ⟨a0, ha0, b0, hb0, hab⟩
  have hne : ((M2 ×ˢ M2).filter fun p => p.1 - p.2 = d).Nonempty :=
    ⟨(a0, b0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha0, hb0⟩, hab⟩⟩
  have hmin := Finset.min'_mem
    (((M2 ×ˢ M2).filter fun p => p.1 - p.2 = d).image fun p => cM2Nat p.1 + cM2Nat p.2) (hne.image _)
  rcases Finset.mem_image.mp hmin with ⟨⟨a, b⟩, hp, hcost⟩
  rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
  rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
  refine ⟨a, ha, b, hb, heq, ?_⟩
  dsimp only [cD2Nat]; simp only [hne, dite_true]; exact hcost

theorem cD2Nat_le_sum_cD1Nat {z : Fin paramL → ℤ}
    (hz : z ∈ Fintype.piFinset fun _ : Fin paramL => M1 - M1) :
    geomProj paramA paramB paramL z ∈ M2 - M2 ∧
    cD2Nat (geomProj paramA paramB paramL z) ≤ ∑ i : Fin paramL, cD1Nat (z i) := by
  choose x y hx hy hsub hcost using fun i => cD1Nat_witness (Fintype.mem_piFinset.mp hz i)
  let a : ℤ := geomProj paramA paramB paramL x
  let b : ℤ := geomProj paramA paramB paramL y
  have ha : a ∈ M2 := by rw [M2_def]; exact Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩
  have hb : b ∈ M2 := by rw [M2_def]; exact Finset.mem_image.mpr ⟨y, Fintype.mem_piFinset.mpr hy, rfl⟩
  have hab : a - b = geomProj paramA paramB paramL z := by
    dsimp only [a, b]; rw [← geomProj_sub]; congr 1; funext i; exact hsub i
  refine ⟨hab ▸ Finset.sub_mem_sub ha hb, ?_⟩
  dsimp only [cD2Nat]
  have hmem : (a, b) ∈ (M2 ×ˢ M2).filter fun p => p.1 - p.2 = geomProj paramA paramB paramL z :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
  have hne : ((M2 ×ˢ M2).filter fun p => p.1 - p.2 = geomProj paramA paramB paramL z).Nonempty :=
    ⟨(a, b), hmem⟩
  simp only [hne, dite_true]
  have hle_min : (((M2 ×ˢ M2).filter fun p => p.1 - p.2 = geomProj paramA paramB paramL z).image
      fun p => cM2Nat p.1 + cM2Nat p.2).min' (hne.image _) ≤ cM2Nat a + cM2Nat b :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
  have hca : cM2Nat a ≤ ∑ i : Fin paramL, cM1Nat (x i) := cM2Nat_le (Fintype.mem_piFinset.mpr hx)
  have hcb : cM2Nat b ≤ ∑ i : Fin paramL, cM1Nat (y i) := cM2Nat_le (Fintype.mem_piFinset.mpr hy)
  have hsum : (∑ i : Fin paramL, cM1Nat (x i)) + (∑ i : Fin paramL, cM1Nat (y i)) =
      ∑ i : Fin paramL, cD1Nat (z i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hcost i
  omega

noncomputable def c3eAlphabet : CostAlphabet where
  M := M2
  B := B2Max
  hB := by rw [B2Max_def, paramL_def, paramB_def]; positivity
  hM_mem := fun _ hx => M2_bounds hx
  h0_mem := zero_mem_M2
  cM := fun z => (cM2Nat z : ℝ)
  cM_nonneg := fun _ _ => Nat.cast_nonneg _
  cM_zero := by
    have hle := cM2Nat_le (Fintype.mem_piFinset.mpr fun _ : Fin paramL => zero_mem_M1)
    have hz : geomProj paramA paramB paramL (fun _ => 0) = 0 := by simp [geomProj_def]
    rw [hz] at hle
    have h0 : ∑ _i : Fin paramL, cM1Nat 0 = 0 := by simp [cM1Nat_zero]
    rw [h0] at hle
    have : cM2Nat 0 = 0 := by omega
    simp [this]
  cS := fun s => (cS2Nat s : ℝ)
  cS_le := fun a ha b hb => by
    rcases cM2Nat_witness ha with ⟨x, hx, rfl, hca⟩
    rcases cM2Nat_witness hb with ⟨y, hy, rfl, hcb⟩
    have hxy : (fun i => x i + y i) ∈ Fintype.piFinset fun _ : Fin paramL => M1 + M1 :=
      Fintype.mem_piFinset.mpr fun i =>
        Finset.add_mem_add (Fintype.mem_piFinset.mp hx i) (Fintype.mem_piFinset.mp hy i)
    have hle := cS2Nat_le hxy
    rw [geomProj_add] at hle
    have hsum : ∑ i : Fin paramL, cS1Nat (x i + y i) ≤
        (∑ i : Fin paramL, cM1Nat (x i)) + (∑ i : Fin paramL, cM1Nat (y i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        cS1Nat_add_le (Fintype.mem_piFinset.mp hx i) (Fintype.mem_piFinset.mp hy i)
    have : cS2Nat (geomProj paramA paramB paramL x + geomProj paramA paramB paramL y) ≤
        cM2Nat (geomProj paramA paramB paramL x) + cM2Nat (geomProj paramA paramB paramL y) := by
      omega
    exact_mod_cast this
  cD := fun d => (cD2Nat d : ℝ)
  cD_nonneg := fun _ _ => Nat.cast_nonneg _
  cD_witness := fun d hd => by
    rcases cD2Nat_witness hd with ⟨a, ha, b, hb, hab, hcost⟩
    exact ⟨a, ha, b, hb, hab, by exact_mod_cast hcost⟩

theorem c3eAlphabet_M_def : c3eAlphabet.M = M2 := by rfl
theorem c3eAlphabet_cS_def : c3eAlphabet.cS = fun s => (cS2Nat s : ℝ) := by rfl
theorem c3eAlphabet_cD_def : c3eAlphabet.cD = fun d => (cD2Nat d : ℝ) := by rfl

def range72 : Finset ℕ := Finset.range 72

theorem range72_def : range72 = Finset.range 72 := by rfl

theorem mem_range72_iff {r : ℕ} : r ∈ range72 ↔ r < 72 := by
  rw [range72_def, Finset.mem_range]


noncomputable def ZS1 (βS : ℝ) : ℝ :=
  ∑ s ∈ M1 + M1, Real.exp (-βS * (cS1Nat s : ℝ))

theorem ZS1_def (βS : ℝ) : ZS1 βS = ∑ s ∈ M1 + M1, Real.exp (-βS * (cS1Nat s : ℝ)) := by rfl

theorem ZS1_pos (βS : ℝ) : 0 < ZS1 βS := by
  rw [ZS1_def]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0 + 0, Finset.add_mem_add zero_mem_M1 zero_mem_M1⟩


def W303 : Finset ℤ :=
  Finset.image₂ (fun (r u : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * u)
    range72 (S0Sum.filter fun u => u ≤ 303)

theorem W303_def : W303 =
    Finset.image₂ (fun (r u : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * u)
      range72 (S0Sum.filter fun u => u ≤ 303) := by rfl

def Whi : Finset ℤ := W303.image fun z => z + (paramB : ℤ)

theorem Whi_def : Whi = W303.image fun z => z + (paramB : ℤ) := by rfl

def Wlo : Finset ℤ :=
  Finset.image₂ (fun (r t : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * t)
    range72 (S0Sum.filter fun t => t ≤ 338)

theorem Wlo_def : Wlo =
    Finset.image₂ (fun (r t : ℕ) => (paramA1 : ℤ) * s1Star r + (paramB1 : ℤ) * t)
      range72 (S0Sum.filter fun t => t ≤ 338) := by rfl

noncomputable def ZD1 (βD : ℝ) : ℝ :=
  ∑ d ∈ M1 - M1, Real.exp (-βD * (cD1Nat d : ℝ))

theorem ZD1_def (βD : ℝ) : ZD1 βD = ∑ d ∈ M1 - M1, Real.exp (-βD * (cD1Nat d : ℝ)) := by rfl

theorem ZD1_pos (βD : ℝ) : 0 < ZD1 βD := by
  rw [ZD1_def]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0 - 0, Finset.sub_mem_sub zero_mem_M1 zero_mem_M1⟩

end C3eDual

end
