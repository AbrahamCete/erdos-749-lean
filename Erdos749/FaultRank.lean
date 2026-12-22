import Erdos749.FjordSummable

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
/-! We use the actual cap of a finite fibre, not the ambient upper bound.
It can double only a bounded number of times along any increasing chain. -/

def height (F : Finset ℕ) :=
  Nat.findGreatest (fun k => ∃ t, k ≤ ways F F t) F.card

lemma at_height (F : Finset ℕ) : ∃ t, height F ≤ ways F F t :=
  Nat.findGreatest_spec (P:=fun k => ∃ t, k ≤ ways F F t) (Nat.zero_le F.card)
    ⟨0,Nat.zero_le _⟩

lemma le_height (F : Finset ℕ) (t : ℕ) : ways F F t ≤ height F :=
  Nat.le_findGreatest (FiniteTest.ways_card_left ..) ⟨t,le_rfl⟩

lemma height_le : height F ≤ C ↔ ∀ t, ways F F t ≤ C := by
  refine ⟨fun h t => (le_height F t).trans h,fun h => ?_⟩
  obtain ⟨t,ht⟩ := at_height F
  exact ht.trans (h t)

lemma height_mono (h : F ⊆ G) : height F ≤ height G := by
  refine height_le.mpr fun t => le_trans ?_ (le_height G t)
  apply card_le_card
  intro u hu
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hu
  exact mem_solutions.mpr ⟨⟨h hx,h hy⟩,he⟩

lemma height_pos (h : x ∈ F) : 0 < height F :=
  lt_of_lt_of_le (card_pos.mpr ⟨(x,x),mem_solutions.mpr ⟨⟨h,h⟩,rfl⟩⟩ :
    0 < ways F F (x+x)) (le_height ..)

def rank (F : Finset ℕ) := Nat.log 2 (height F)

lemma rank_mono (h : F ⊆ G) : rank F ≤ rank G :=
  Nat.log_mono_right (height_mono h)

lemma rank_upper (F : Finset ℕ) : height F < 2*2^rank F := by
  rw [mul_comm,← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

lemma rank_lower (hx : x ∈ F) : 2^rank F ≤ height F :=
  Nat.pow_log_le_self _ (height_pos hx).ne'

lemma height_witness (h : b ≤ height F) :
    ∃ t, Nonempty (Fin b ↪ ↥(solutions F F t)) := by
  obtain ⟨t,ht⟩ := at_height F
  exact ⟨t,Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,Fintype.card_coe];exact h.trans ht)⟩

def row (F : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) := F.filter fun y => f y = f x

variable {f g : ℕ → ℕ}

lemma row_mem : y ∈ row F f x ↔ y ∈ F ∧ f y = f x := mem_filter
lemma row_self (hx : x ∈ F) : x ∈ row F f x := row_mem.mpr ⟨hx,rfl⟩
lemma row_sub (F : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : row F f x ⊆ F := filter_subset ..
lemma row_eq (h : f x = f y) : row F f x = row F f y := by
  ext; rw [row_mem,row_mem,h]

end Erdos749.Fault
