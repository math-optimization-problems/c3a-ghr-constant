module

public import SumDiffUpperBound.ConditionalCopy


@[expose] public section

open scoped BigOperators Classical
open Finset

namespace C3aGHR

namespace NonShannon

open FinProb

section FiveVar

variable {Ω : Type*} {α β γ δ ε : Type*} [Fintype Ω]

def sel5 (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) (m : ℕ) (ω : Ω) :
    Option α × Option β × Option γ × Option δ × Option ε :=
  ((if m % 2 = 1 then some (a ω) else none),
   (if (m / 2) % 2 = 1 then some (b ω) else none),
   (if (m / 4) % 2 = 1 then some (c ω) else none),
   (if (m / 8) % 2 = 1 then some (d ω) else none),
   (if (m / 16) % 2 = 1 then some (z ω) else none))

noncomputable def h5 (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) (m : ℕ) : ℝ :=
  H μ (sel5 a b c d z m)

noncomputable def cmi5 (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) (x y w : ℕ) : ℝ :=
  h5 μ a b c d z (x ||| w) + h5 μ a b c d z (y ||| w) -
    h5 μ a b c d z (x ||| y ||| w) - h5 μ a b c d z w

lemma h5_zero (μ : FinProb Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) :
    h5 μ a b c d z 0 = 0 := by
  unfold h5 sel5
  simpa using H_const μ ((none : Option α), (none : Option β), (none : Option γ),
    (none : Option δ), (none : Option ε))

private lemma bit_or_test (m₁ m₂ k : ℕ) :
    ((m₁ ||| m₂) / 2 ^ k) % 2 = 1 ↔ (m₁ / 2 ^ k) % 2 = 1 ∨ (m₂ / 2 ^ k) % 2 = 1 := by
  have htest : ∀ n : ℕ, (n / 2 ^ k) % 2 = 1 ↔ n.testBit k = true := fun n => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    cases h : (n / 2 ^ k) % 2 with
    | zero => simp
    | succ r => have hr : r = 0 := by have := Nat.mod_lt n (by norm_num : 0 < 2); omega
                subst hr; simp
  rw [htest, htest, htest, Nat.testBit_or, Bool.or_eq_true]

omit [Fintype Ω] in
private lemma sel_bit_iff {τ : Type*} (f : Ω → τ) (m₁ m₂ k : ℕ) (ω₁ ω₂ : Ω) :
    ((if (m₁ / 2 ^ k) % 2 = 1 then some (f ω₁) else none) =
     (if (m₁ / 2 ^ k) % 2 = 1 then some (f ω₂) else none) ∧
     (if (m₂ / 2 ^ k) % 2 = 1 then some (f ω₁) else none) =
     (if (m₂ / 2 ^ k) % 2 = 1 then some (f ω₂) else none)) ↔
    (if ((m₁ ||| m₂) / 2 ^ k) % 2 = 1 then some (f ω₁) else none) =
    (if ((m₁ ||| m₂) / 2 ^ k) % 2 = 1 then some (f ω₂) else none) := by
  have hor := bit_or_test m₁ m₂ k
  by_cases h1 : (m₁ / 2 ^ k) % 2 = 1 <;> by_cases h2 : (m₂ / 2 ^ k) % 2 = 1
  · simp [h1, h2, hor.mpr (Or.inl h1)]
  · simp [h1, h2, hor.mpr (Or.inl h1)]
  · simp [h1, h2, hor.mpr (Or.inr h2)]
  · have h12 : ¬((m₁ ||| m₂) / 2 ^ k) % 2 = 1 := fun h => by
      rcases hor.mp h with h' | h' <;> contradiction
    simp [h1, h2, h12]

omit [Fintype Ω] in
private lemma sel5_pair_iff (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε)
    (m₁ m₂ : ℕ) (ω₁ ω₂ : Ω) :
    (sel5 a b c d z m₁ ω₁ = sel5 a b c d z m₁ ω₂ ∧
     sel5 a b c d z m₂ ω₁ = sel5 a b c d z m₂ ω₂) ↔
    sel5 a b c d z (m₁ ||| m₂) ω₁ = sel5 a b c d z (m₁ ||| m₂) ω₂ := by
  have h0 := sel_bit_iff a m₁ m₂ 0 ω₁ ω₂
  have h1 := sel_bit_iff b m₁ m₂ 1 ω₁ ω₂
  have h2 := sel_bit_iff c m₁ m₂ 2 ω₁ ω₂
  have h3 := sel_bit_iff d m₁ m₂ 3 ω₁ ω₂
  have h4 := sel_bit_iff z m₁ m₂ 4 ω₁ ω₂
  have hp2 : (2 : ℕ) ^ 2 = 4 := rfl
  have hp3 : (2 : ℕ) ^ 3 = 8 := rfl
  have hp4 : (2 : ℕ) ^ 4 = 16 := rfl
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at h0 h1
  rw [hp2] at h2; rw [hp3] at h3; rw [hp4] at h4
  simp only [sel5, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a1, b1, c1, d1, z1⟩, ⟨a2, b2, c2, d2, z2⟩⟩
    exact ⟨h0.mp ⟨a1, a2⟩, h1.mp ⟨b1, b2⟩, h2.mp ⟨c1, c2⟩, h3.mp ⟨d1, d2⟩, h4.mp ⟨z1, z2⟩⟩
  · rintro ⟨a12, b12, c12, d12, z12⟩
    exact ⟨⟨(h0.mpr a12).1, (h1.mpr b12).1, (h2.mpr c12).1, (h3.mpr d12).1, (h4.mpr z12).1⟩,
           ⟨(h0.mpr a12).2, (h1.mpr b12).2, (h2.mpr c12).2, (h3.mpr d12).2, (h4.mpr z12).2⟩⟩

lemma cmi5_nonneg (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) (x y w : ℕ) :
    0 ≤ cmi5 μ a b c d z x y w := by
  have hsub := H_submodularity μ (sel5 a b c d z x) (sel5 a b c d z y) (sel5 a b c d z w)
  have hxw : H μ (fun ω => (sel5 a b c d z x ω, sel5 a b c d z w ω)) = h5 μ a b c d z (x ||| w) :=
    H_eq_of_same_partition _ _ _ fun ω₁ ω₂ _ _ => by rw [Prod.mk.injEq]; exact sel5_pair_iff a b c d z x w ω₁ ω₂
  have hyw : H μ (fun ω => (sel5 a b c d z y ω, sel5 a b c d z w ω)) = h5 μ a b c d z (y ||| w) :=
    H_eq_of_same_partition _ _ _ fun ω₁ ω₂ _ _ => by rw [Prod.mk.injEq]; exact sel5_pair_iff a b c d z y w ω₁ ω₂
  have hxyw : H μ (fun ω => ((sel5 a b c d z x ω, sel5 a b c d z y ω), sel5 a b c d z w ω)) =
      h5 μ a b c d z (x ||| y ||| w) := by
    apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
    have h1 := sel5_pair_iff a b c d z x y ω₁ ω₂
    have h2 := sel5_pair_iff a b c d z (x ||| y) w ω₁ ω₂
    rw [Prod.mk.injEq, Prod.mk.injEq]; tauto
  have hw : H μ (sel5 a b c d z w) = h5 μ a b c d z w := rfl
  unfold cmi5; linarith

noncomputable def ing5 (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) : ℝ :=
  -cmi5 μ a b c d z 1 2 0 + cmi5 μ a b c d z 1 2 4 +
    cmi5 μ a b c d z 1 2 8 + cmi5 μ a b c d z 4 8 0

noncomputable def ing5Sw (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) : ℝ :=
  -cmi5 μ a b c d z 1 4 0 + cmi5 μ a b c d z 1 4 2 +
    cmi5 μ a b c d z 1 4 8 + cmi5 μ a b c d z 2 8 0

noncomputable def M5 (k : ℕ) (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) : ℝ :=
  cmi5 μ a b c d z 2 16 1 +
  (k : ℝ) * (ing5 μ a b c d z + cmi5 μ a b c d z 1 16 2 + cmi5 μ a b c d z 1 2 16) +
  ((k * (k - 1) / 2 : ℕ) : ℝ) * (cmi5 μ a b c d z 1 4 2 + cmi5 μ a b c d z 1 2 4)

noncomputable def M5Sw (k : ℕ) (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) : ℝ :=
  cmi5 μ a b c d z 2 16 1 +
  (k : ℝ) * (ing5Sw μ a b c d z + cmi5 μ a b c d z 1 16 2 + cmi5 μ a b c d z 1 2 16) +
  ((k * (k - 1) / 2 : ℕ) : ℝ) * (cmi5 μ a b c d z 1 4 2 + cmi5 μ a b c d z 1 2 4)

noncomputable def C5 (k : ℕ) (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) : ℝ :=
  cmi5 μ a b c d z 1 2 16 +
  (k : ℝ) * (ing5 μ a b c d z + cmi5 μ a b c d z 1 16 2 + cmi5 μ a b c d z 2 16 1) +
  ((k * (k - 1) / 2 : ℕ) : ℝ) * (cmi5 μ a b c d z 1 4 2 + cmi5 μ a b c d z 2 4 1)

noncomputable def C5Sw (k : ℕ) (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) : ℝ :=
  cmi5 μ a b c d z 1 2 16 +
  (k : ℝ) * (ing5Sw μ a b c d z + cmi5 μ a b c d z 1 16 2 + cmi5 μ a b c d z 2 16 1) +
  ((k * (k - 1) / 2 : ℕ) : ℝ) * (cmi5 μ a b c d z 1 4 2 + cmi5 μ a b c d z 2 4 1)

lemma choose2_cast (k : ℕ) :
    ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have heven : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => simp
    | succ n => simpa [Nat.mul_comm] using Nat.even_mul_succ_self n |>.two_dvd
  have hreal : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    cases k with
    | zero => simp
    | succ n =>
      have h1 : (2 : ℝ) * (((n + 1) * n / 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' heven
      push_cast at h1 ⊢; linarith
  linarith

lemma copy5_over_ab (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε) :
    ∃ (μ' : FinProb (Ω × Ω)),
      (∀ m : ℕ, m < 16 →
        h5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1) (fun ω => z ω.2) m =
        h5 μ a b c d z m) ∧
      (∀ m ∈ ([1, 2, 3, 16, 17, 18, 19] : List ℕ),
        h5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1) (fun ω => z ω.2) m =
        h5 μ a b c d z m) ∧
      cmi5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1) (fun ω => z ω.2) 12 16 3 = 0 := by
  obtain ⟨μ', hlaw1, hlaw2, _⟩ := copy_lemma μ z (fun ω => (a ω, b ω)) (fun ω => (c ω, d ω))
  refine ⟨μ', ?_, ?_, ?_⟩
  · intro m hm
    have hbit4 : (m / 16) % 2 = 0 := by omega
    have hlaw_abcd : SameLaw μ' (fun ω => (a ω.1, b ω.1, c ω.1, d ω.1))
        μ (fun ω => (a ω, b ω, c ω, d ω)) :=
      sameLaw_comp hlaw1 (fun t => (t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2))
    let proj : α × β × γ × δ → Option α × Option β × Option γ × Option δ × Option ε :=
      fun t => ((if m % 2 = 1 then some t.1 else none), (if (m / 2) % 2 = 1 then some t.2.1 else none),
        (if (m / 4) % 2 = 1 then some t.2.2.1 else none), (if (m / 8) % 2 = 1 then some t.2.2.2 else none), none)
    have hsame := H_eq_of_same_law (sameLaw_comp hlaw_abcd proj)
    have hL : sel5 (fun ω : Ω × Ω => a ω.1) (fun ω : Ω × Ω => b ω.1) (fun ω : Ω × Ω => c ω.1)
        (fun ω : Ω × Ω => d ω.1) (fun ω : Ω × Ω => z ω.2) m = proj ∘ (fun ω : Ω × Ω => (a ω.1, b ω.1, c ω.1, d ω.1)) :=
      funext fun ω => by simp [sel5, proj, hbit4]
    have hR : sel5 a b c d z m = proj ∘ (fun ω => (a ω, b ω, c ω, d ω)) :=
      funext fun ω => by simp [sel5, proj, hbit4]
    unfold h5; rw [hL, hR]; exact hsame
  · intro m hm
    have hbit23 : (m / 4) % 2 = 0 ∧ (m / 8) % 2 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    let proj : ε × (α × β) → Option α × Option β × Option γ × Option δ × Option ε :=
      fun t => ((if m % 2 = 1 then some t.2.1 else none), (if (m / 2) % 2 = 1 then some t.2.2 else none),
        none, none, (if (m / 16) % 2 = 1 then some t.1 else none))
    have hsame := H_eq_of_same_law (sameLaw_comp hlaw2 proj)
    have hL : sel5 (fun ω : Ω × Ω => a ω.1) (fun ω : Ω × Ω => b ω.1) (fun ω : Ω × Ω => c ω.1)
        (fun ω : Ω × Ω => d ω.1) (fun ω : Ω × Ω => z ω.2) m = proj ∘ (fun ω : Ω × Ω => (z ω.2, a ω.1, b ω.1)) :=
      funext fun ω => by simp [sel5, proj, hbit23.1, hbit23.2]
    have hR : sel5 a b c d z m = proj ∘ (fun ω => (z ω, a ω, b ω)) :=
      funext fun ω => by simp [sel5, proj, hbit23.1, hbit23.2]
    unfold h5; rw [hL, hR]; exact hsame
  · have hle0 : cmi5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1)
        (fun ω => z ω.2) 12 16 3 ≤ 0 := by
      have hsub := H_submodularity μ'
        (fun ω => z ω.1) (fun ω => z ω.2) (fun ω => ((a ω.1, b ω.1), (c ω.1, d ω.1)))
      have h1 : H μ' (fun ω => ((z ω.1, z ω.2), ((a ω.1, b ω.1), (c ω.1, d ω.1)))) =
          H μ' (fun ω => ((z ω.1, (c ω.1, d ω.1)), (z ω.2, (a ω.1, b ω.1)))) :=
        H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
      have h2 : H μ' (fun ω => (z ω.1, ((a ω.1, b ω.1), (c ω.1, d ω.1)))) =
          H μ' (fun ω => ((z ω.1, (c ω.1, d ω.1)), (a ω.1, b ω.1))) :=
        H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
      have h3 : H μ' (fun ω => (z ω.2, ((a ω.1, b ω.1), (c ω.1, d ω.1)))) =
          h5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1) (fun ω => z ω.2) 31 :=
        H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp [sel5, Prod.mk.injEq]; tauto
      have h4 : H μ' (fun ω => ((a ω.1, b ω.1), (c ω.1, d ω.1))) =
          h5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1) (fun ω => z ω.2) 15 :=
        H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp [sel5, Prod.mk.injEq]; tauto
      have h5ab : H μ' (fun ω => (a ω.1, b ω.1)) =
          h5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1) (fun ω => z ω.2) 3 :=
        H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp [sel5, Prod.mk.injEq]
      have h5abz : H μ' (fun ω => (z ω.2, (a ω.1, b ω.1))) =
          h5 μ' (fun ω => a ω.1) (fun ω => b ω.1) (fun ω => c ω.1) (fun ω => d ω.1) (fun ω => z ω.2) 19 :=
        H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp [sel5, Prod.mk.injEq]; tauto
      unfold cmi5; norm_num; linarith
    exact le_antisymm hle0 (cmi5_nonneg _ _ _ _ _ _ 12 16 3)

lemma h5_swap_bc (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε)
    (m₁ m₂ : ℕ) (h0 : m₁ % 2 = m₂ % 2) (h1 : (m₁ / 2) % 2 = (m₂ / 4) % 2)
    (h2 : (m₁ / 4) % 2 = (m₂ / 2) % 2) (h3 : (m₁ / 8) % 2 = (m₂ / 8) % 2)
    (h4 : (m₁ / 16) % 2 = (m₂ / 16) % 2) :
    h5 μ a c b d z m₁ = h5 μ a b c d z m₂ := by
  apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
  simp only [sel5, Prod.mk.injEq, h0, h1, h2, h3, h4]; tauto

omit [Fintype Ω] in
lemma option_ite_eq_iff {τ : Type*} (p : Prop) [Decidable p] (x y : τ) :
    ((if p then some x else none) = (if p then some y else none)) ↔ (p → x = y) := by
  by_cases hp : p <;> simp [hp]

lemma h5_cond_z (μ : FinProb Ω)
    (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → δ) (z : Ω → ε)
    (m₁ m₂ : ℕ)
    (h0 : m₁ % 2 = m₂ % 2) (h1 : (m₁ / 2) % 2 = (m₂ / 2) % 2)
    (h2 : ((m₁ / 4) % 2 = 1 ∨ (m₁ / 16) % 2 = 1) ↔ (m₂ / 4) % 2 = 1)
    (h3 : (m₁ / 8) % 2 = (m₂ / 8) % 2) (h4 : (m₁ ≠ 0) ↔ (m₂ / 16) % 2 = 1) (hm₁ : m₁ < 32) :
    h5 μ (fun ω => (a ω, z ω)) (fun ω => (b ω, z ω)) (fun ω => (c ω, z ω))
         (fun ω => (d ω, z ω)) (fun ω => (c ω, z ω)) m₁ = h5 μ a b c d z m₂ := by
  apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
  have hm_or : m₁ ≠ 0 ↔ m₁ % 2 = 1 ∨ (m₁ / 2) % 2 = 1 ∨ (m₁ / 4) % 2 = 1 ∨
      (m₁ / 8) % 2 = 1 ∨ (m₁ / 16) % 2 = 1 := by omega
  simp only [sel5, Prod.mk.injEq, option_ite_eq_iff]; constructor
  · rintro ⟨ha, hb, hc, hd, hz⟩
    refine ⟨fun h => (ha (h0.symm ▸ h)).1, fun h => (hb (h1.symm ▸ h)).1,
            fun h => ?_, fun h => (hd (h3.symm ▸ h)).1, fun h => ?_⟩
    · rcases h2.mpr h with h' | h'
      · exact (hc h').1
      · exact (hz h').1
    · rcases hm_or.mp (h4.mpr h) with h' | h' | h' | h' | h'
      · exact (ha h').2
      · exact (hb h').2
      · exact (hc h').2
      · exact (hd h').2
      · exact (hz h').2
  · rintro ⟨ha, hb, hc, hd, hz⟩
    have hz_all : m₁ ≠ 0 → z ω₁ = z ω₂ := fun h => hz (h4.mp h)
    exact ⟨fun h => ⟨ha (h0 ▸ h), hz_all (hm_or.mpr (Or.inl h))⟩,
           fun h => ⟨hb (h1 ▸ h), hz_all (hm_or.mpr (Or.inr (Or.inl h)))⟩,
           fun h => ⟨hc (h2.mp (Or.inl h)), hz_all (hm_or.mpr (Or.inr (Or.inr (Or.inl h))))⟩,
           fun h => ⟨hd (h3 ▸ h), hz_all (hm_or.mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩,
           fun h => ⟨hc (h2.mp (Or.inr h)), hz_all (hm_or.mpr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩⟩

end FiveVar

end NonShannon

end C3aGHR
