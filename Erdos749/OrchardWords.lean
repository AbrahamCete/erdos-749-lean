import Erdos749.OrchardPencil

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

open scoped Pointwise
open Submodule Module
variable {K ι X : Type} [Field K]

variable (z : ι → X → K)

/-- Linear coordinate forms, before any choice of backgrounds. -/
def linear : Submodule K (X → K) := span K (Set.range z)

/-- The squarefree products will span the functions on a small fibre. -/
def thin : Submodule K (X → K) :=
  span K (Set.range fun s : Finset ι => ∏ i ∈ s, z i)

lemma var_mem (i : ι) : z i ∈ linear z := subset_span (Set.mem_range_self i)

lemma thin_mem (s : Finset ι) : ∏ i ∈ s, z i ∈ thin z :=
  subset_span (Set.mem_range_self s)

lemma product_mem (s : Finset ι) : ∏ i ∈ s, z i ∈ Set.range z ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact Set.mem_mul.mpr ⟨_, Set.mem_range_self i, _, ih, rfl⟩

lemma product_linear (s : Finset ι) : ∏ i ∈ s, z i ∈ linear z ^ s.card := by
  rw [linear, span_pow]
  exact subset_span (product_mem z s)

lemma repeated (k : ℕ) {f : X → K} (hf : f ∈ Set.range z ^ k) :
    (∃ s : Finset ι, s.card = k ∧ f = ∏ i ∈ s, z i) ∨
    (2 ≤ k ∧ ∃ i, ∃ m ∈ Set.range z ^ (k - 2), f = z i ^ 2 * m) := by
  induction k generalizing f with
  | zero =>
    have : f = 1 := by simpa using hf
    exact .inl ⟨∅, by simp, by simp [this]⟩
  | succ k ih =>
    rw [pow_succ'] at hf
    obtain ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩ := Set.mem_mul.mp hf
    rcases ih hg with ⟨s, rfl, rfl⟩ | ⟨hk, j, m, hm, rfl⟩
    · by_cases hi : i ∈ s
      · have : 0 < s.card := card_pos.mpr ⟨_, hi⟩
        refine .inr ⟨by omega, i, ∏ j ∈ s.erase i, z j, ?_, ?_⟩
        · rw [show s.card + 1 - 2 = (s.erase i).card by rw [card_erase_of_mem hi]; omega]
          exact product_mem z _
        · rw [← mul_prod_erase s z hi, sq, mul_assoc]
      · exact .inl ⟨insert i s, card_insert_of_notMem hi, (prod_insert hi).symm⟩
    · refine .inr ⟨by omega, j, z i * m, ?_, mul_left_comm _ _ _⟩
      rw [show k + 1 - 2 = k - 2 + 1 by omega, pow_succ']
      exact Set.mem_mul.mpr ⟨_, Set.mem_range_self i, _, hm, rfl⟩

/-- Perturbing any repeated factor by a prescribed quadratic form still
spans the entire homogeneous component outside a bounded set of slopes. -/
theorem word_pencil [Fintype ι] (H : ι → X → K) (hH : ∀ i, H i ∈ linear z ^ 2) (k : ℕ) :
    ∃ B : Finset K, B.card ≤ Fintype.card ι ^ k ∧ ∀ a ∉ B, ∀ P : Submodule K (X → K),
      thin z ≤ P →
      (2 ≤ k → ∀ i, ∀ m ∈ linear z ^ (k - 2), (z i ^ 2 + a • H i) * m ∈ P) →
      linear z ^ k ≤ P := by
  let W := (univ.image z) ^ k
  let f : W → X → K := fun i => i.1
  have he : Set.range f = Set.range z ^ k := by
    change Set.range (Subtype.val : W → _) = _
    rw [Subtype.range_coe, show W = _ from rfl, Finset.coe_pow]
    simp
  have he' : span K (Set.range f) = linear z ^ k := by rw [he, linear, span_pow]
  have opt (w : W) : ∃ g ∈ span K (Set.range f),
      ∀ a : K, ∀ P : Submodule K (X → K), thin z ≤ P →
        (2 ≤ k → ∀ i, ∀ m ∈ linear z ^ (k - 2), (z i ^ 2 + a • H i) * m ∈ P) →
        f w + a • g ∈ P := by
    have hw : f w ∈ Set.range z ^ k := he ▸ Set.mem_range_self w
    rcases repeated z k hw with ⟨s, -, hs⟩ | ⟨hk, i, m, hm, h⟩
    · exact ⟨0, zero_mem _, fun a P ht _ => by simpa [hs] using ht (thin_mem z s)⟩
    · have hml : m ∈ linear z ^ (k - 2) := by
        rw [linear, span_pow]
        exact subset_span hm
      refine ⟨H i * m, ?_, fun a P _ hp => ?_⟩
      · rw [he', ← Nat.add_sub_of_le hk, pow_add]
        exact mul_mem_mul (hH i) hml
      · simpa only [h, add_mul, smul_mul_assoc] using hp hk i m hml
  choose g hmem hg using opt
  obtain ⟨B, hc, hB⟩ := pencil f g hmem
  refine ⟨B, hc.trans ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact card_pow_le.trans (Nat.pow_le_pow_left (card_image_le.trans (le_of_eq card_univ)) _)
  intro a ha P ht hp
  rw [← he']
  apply (hB a ha).trans
  refine span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  exact hg w a P ht hp

end Erdos749.Orchard
