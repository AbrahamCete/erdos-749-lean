import Erdos749.OrchardRisk

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {I A : Type} [Zero A] {U : Finset I} {R : I → Finset A} {i j : I}

def crew (U : Finset I) (R : I → Finset A) : Finset (I → A) :=
  (tables U (U.biUnion R)).filter fun f => ∀ i ∈ U, f i ∈ R i

lemma in_crew {f} : f ∈ crew U R ↔ (∀ i ∈ U, f i ∈ R i) ∧ (∀ i ∉ U, f i = 0) := by
  rw [crew, mem_filter, tables_mem]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun i hi =>
    mem_biUnion.mpr ⟨i, hi, h.1 _ hi⟩, h.2⟩, h.1⟩⟩

lemma crew_nonempty (U : Finset I) (h : ∀ i, (R i).Nonempty) : (crew U R).Nonempty := by
  choose f hf using h
  exact ⟨fun i => if i ∈ U then f i else 0, in_crew.mpr
    ⟨fun i hi => by simpa [hi] using hf i, fun i hi => by simp [hi]⟩⟩

def spoiled (U : Finset I) (R : I → Finset A) (i j : I) (H : Finset (A × A)) :=
  (crew U R).filter fun f => (f i, f j) ∈ H

/-- Two distinct coordinates can be freely resampled. -/
theorem resample (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (hr : ∀ i, (R i).Nonempty) {H : Finset (A × A)} {L : ℕ}
    (hh : H.card * L ≤ (R i ×ˢ R j).card) :
    (spoiled U R i j H).card * L ≤ (crew U R).card := by
  let send (x : (I → A) × (A × A)) : (I → A) × (A × A) :=
    ((fun k => if k = i then x.2.1 else if k = j then x.2.2 else x.1 k),
      (x.1 i, x.1 j))
  have hs : Function.Involutive send := by
    rintro ⟨f, a, b⟩
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = i
      · simp [send, h]
      by_cases h' : k = j <;> simp [send, h, h', hne.symm]
    · simp [send, hne.symm]
  have hc : (spoiled U R i j H).card * (R i ×ˢ R j).card ≤ (crew U R).card * H.card := by
    rw [← card_product, ← card_product]
    refine card_le_card_of_injOn send ?_ hs.injective.injOn
    rintro ⟨f, a, b⟩ hx
    obtain ⟨hf, ha⟩ := mem_product.mp hx
    obtain ⟨hf, ht⟩ := mem_filter.mp hf
    obtain ⟨ha, hb⟩ := mem_product.mp ha
    obtain ⟨hf, hf'⟩ := in_crew.mp hf
    refine mem_product.mpr ⟨in_crew.mpr ⟨?_, ?_⟩, ht⟩
    · intro k hk
      by_cases h : k = i
      · simpa [send, h] using ha
      by_cases h' : k = j
      · simpa [send, h', hne.symm] using hb
      simpa [send, h, h'] using hf k hk
    · intro k hk
      have h : k ≠ i := fun e => hk (e.symm ▸ hi)
      have h' : k ≠ j := fun e => hk (e.symm ▸ hj)
      simpa [send, h, h'] using hf' k hk
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ((hr i).product (hr j)))
  calc
    _ = (spoiled U R i j H).card * (R i ×ˢ R j).card * L := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hc
    _ = (crew U R).card * (H.card * L) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hh

omit [Zero A] in
lemma geometric {U : Finset I} {f : I → ℕ} (hi : Function.Injective f)
    {B : I → Finset A} {L k : ℕ} (hk : ∀ i ∈ U, k ≤ f i)
    (h : ∀ i ∈ U, (B i).card * 2 ^ (f i + 2) ≤ L) :
    (U.biUnion B).card * 2 ^ (k + 1) ≤ L := by
  induction U using Finset.strongInductionOn generalizing k with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hU | hU
    · simp [hU]
    obtain ⟨i, hi', hm⟩ := U.exists_min_image f hU
    have hh := ih (U.erase i) (erase_ssubset hi') (k := f i + 1) (by
      intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (hm _ hj) (fun e => hne (hi e.symm)))
      (fun j hj => h _ (mem_of_mem_erase hj))
    have hx : U.biUnion B = B i ∪ (U.erase i).biUnion B := by
      conv => lhs; rw [← insert_erase hi', biUnion_insert]
    rw [hx]
    apply (Nat.mul_le_mul (card_union_le _ _) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.succ_le_succ (hk i hi')))).trans
    have hb := h i hi'
    rw [pow_succ 2 (f i + 1)] at hh hb
    rw [add_mul, Nat.succ_eq_add_one]
    rw [← mul_assoc] at hh hb
    omega

end Erdos749.Orchard
