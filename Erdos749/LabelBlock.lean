import Erdos749.LabelApart

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
A block of arbitrarily many consecutive levels has at most a fixed
number of appreciable levels with small projections. The threshold
applied to the projections depends on the block length.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

variable {T : ℕ}

def quota (s g r : ℕ) := 16*16^s*g^r

def depth (s r T : ℕ) := 8*16^s*r*16^T

lemma depth_le (r s : ℕ) (hi : i < j+T) :
    8*16^s*r*16^i ≤ 4^(depth s r T)*16^j := by
  calc
    _ ≤ 8*16^s*r*16^(j+T) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi.le)
    _ = depth s r T*16^j := by unfold depth; rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))

lemma disjoint_edges (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) (s d : ℕ)
    (X : Finset ℕ) : (↑X : Set ℕ).PairwiseDisjoint
      (fun i => edges (fresh A s i) d I f) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hp hq
  have hh (t) (h : p ∈ edges (fresh A s t) d I f) : p.1 ∈ fresh A s t :=
    (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  exact disjoint_left.mp (fresh_disjoint A s hij) (hh _ hp) (hh _ hq)

lemma Model.total_edges (h : Model A I f g) (X : Finset ℕ) (s j : ℕ) :
    (∑ i ∈ X, (edges (fresh A s i) (16^j) I f).card) ≤ 2*16^j*g^I.card := by
  rw [← card_biUnion (disjoint_edges A I f s (16^j) X)]
  refine h.near ?_
  intro p hp
  obtain ⟨i,_,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hb,ha⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hb).1
  have hn := (fresh_sub A s i).trans inter_subset_left
  exact ⟨⟨hn hx,hn hy⟩,ha,bins_near (by positivity) hb⟩

lemma Model.block (h : Model A I f g)
    (hx : ∀ i ∈ X, s ≤ i ∧ hot A s i ∧ quiet A I f (depth s I.card T) i)
    (hb : ∀ i ∈ X, j ≤ i ∧ i < j+T) :
    X.card ≤ quota s g I.card := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (16:ℕ)^j)
  calc
    _ = ∑ _i ∈ X, 16^j := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ X, 8*16^s*(edges (fresh A s i) (16^j) I f).card := by
      exact sum_le_sum fun i hi => h.many (hx i hi).2.1 (hx i hi).1
        (hb i hi).1 (depth_le _ _ (hb i hi).2) (hx i hi).2.2
    _ ≤ 8*16^s*(2*16^j*g^I.card) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (h.total_edges X s j)
    _ = _ := by unfold quota; ring

lemma Model.count_quiet {a : ℕ} (h : Model A I f g) (hX : X ⊆ Ico a (a+N))
    (hx : ∀ i ∈ X, s ≤ i ∧ hot A s i ∧ quiet A I f (depth s I.card T) i)
    (ht : b * quota s g I.card ≤ T) (ht' : 0 < T) :
    b*X.card ≤ N+T := by
  have hh : Set.MapsTo (fun i => (i-a)/T) X (range (N/T+1)) := by
    intro i hi
    have := mem_Ico.mp (hX hi)
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right (by omega : i-a ≤ N)))
  have he : X.card ≤ (N/T+1)*quota s g I.card := by
    rw [card_eq_sum_card_fiberwise hh]
    calc
      _ ≤ ∑ _j ∈ range (N/T+1), quota s g I.card := by
        refine sum_le_sum fun j _ => h.block
          (fun i hi => hx i (mem_filter.mp hi).1) (j := a+T*j) ?_
        intro i hi
        have := mem_Ico.mp (hX (mem_filter.mp hi).1)
        rw [← (mem_filter.mp hi).2]
        have := Nat.mul_div_le (i-a) T
        have ht₀ := Nat.lt_mul_div_succ (i-a) ht'
        rw [mul_add,mul_one] at ht₀
        omega
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  calc
    _ ≤ b*((N/T+1)*quota s g I.card) := Nat.mul_le_mul_left _ he
    _ = (b*quota s g I.card)*(N/T+1) := by ring
    _ ≤ T*(N/T+1) := Nat.mul_le_mul_right _ ht
    _ ≤ _ := by rw [mul_add,mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

end Erdos749.Label
