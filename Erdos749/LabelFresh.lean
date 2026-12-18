import Erdos749.LabelShadow

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Choose pairwise disjoint witnesses of an appreciable prefix count.
There is no uniform size bound assumed on A.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

def trimmed (A : Finset ℕ) (s i : ℕ) : Finset ℕ :=
  (exists_subset_card_eq (min_le_right (4^i/4^s) (front A i).card)).choose

lemma trimmed_spec (A : Finset ℕ) (s i : ℕ) :
    trimmed A s i ⊆ front A i ∧ (trimmed A s i).card = min (4^i/4^s) (front A i).card :=
  (exists_subset_card_eq (min_le_right (4^i/4^s) (front A i).card)).choose_spec

lemma trimmed_size (A : Finset ℕ) (s i : ℕ) :
    4^s*(trimmed A s i).card ≤ 4^i := by
  rw [(trimmed_spec _ _ _).2]
  exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)

lemma trimmed_exact (h : hot A s i) (hi : s ≤ i) :
    4^s*(trimmed A s i).card = 4^i := by
  have he : 4^s*(4^i/4^s) = 4^i := Nat.mul_div_cancel' (pow_dvd_pow _ hi)
  have hl : 4^i/4^s ≤ (front A i).card :=
    Nat.le_of_mul_le_mul_left (he.le.trans h) (by positivity)
  rw [(trimmed_spec _ _ _).2,min_eq_left hl,he]

def earlier (A : Finset ℕ) (s i : ℕ) := (range i).biUnion (trimmed A s)

lemma earlier_size (A : Finset ℕ) (s i : ℕ) :
    3*(4^s*(earlier A s i).card) ≤ 4^i := by
  have hh : 3*(∑ j ∈ range i, 4^j)+1 = (4:ℕ)^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ,pow_succ]; omega
  have he : 4^s*(earlier A s i).card ≤ ∑ j ∈ range i, 4^j := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => trimmed_size A s j
  omega

def fresh (A : Finset ℕ) (s i : ℕ) := trimmed A s i \ earlier A s i

lemma fresh_sub (A : Finset ℕ) (s i : ℕ) : fresh A s i ⊆ front A i :=
  sdiff_subset.trans (trimmed_spec _ _ _).1

lemma fresh_size (A : Finset ℕ) (s i : ℕ) : (fresh A s i).card ≤ 4^i := by
  refine (card_le_card sdiff_subset).trans ?_
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (trimmed_size A s i)

lemma fresh_lower (h : hot A s i) (hi : s ≤ i) :
    4^i ≤ 2*4^s*(fresh A s i).card := by
  have h₀ : (trimmed A s i).card ≤ (fresh A s i).card + (earlier A s i).card := by
    have := card_sdiff_add_card_inter (trimmed A s i) (earlier A s i)
    unfold fresh
    have := card_le_card (inter_subset_right (s₁ := trimmed A s i) (s₂ := earlier A s i))
    omega
  have hh := Nat.mul_le_mul_left (4^s) h₀
  rw [trimmed_exact h hi,mul_add] at hh
  rw [mul_assoc]
  have := earlier_size A s i
  omega

lemma fresh_disjoint (A : Finset ℕ) (s : ℕ) (h : i ≠ j) :
    Disjoint (fresh A s i) (fresh A s j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hl,hu⟩ := mem_sdiff.mp hx
  obtain ⟨hl',hu'⟩ := mem_sdiff.mp hy
  rcases h.lt_or_gt with he | he
  · exact hu' (mem_biUnion.mpr ⟨i,mem_range.mpr he,hl⟩)
  · exact hu (mem_biUnion.mpr ⟨j,mem_range.mpr he,hl'⟩)

end Erdos749.Label
