import Erdos749.HearthPins

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
/-! Reserve one unordered slot in advance for every still outstanding
target. The prescribed edge spends that slot, not the random budget. -/

def load (F : Finset ℕ) (u : ℕ) := (ways F F u + 1)/2

def score (F : Finset ℕ) (R : Set ℕ) (u : ℕ) :=
  load F u + if u ∈ R then 1 else 0

def plant (F : Finset ℕ) (t x : ℕ) := insert (t-x) (insert x F)

lemma one (x : ℕ) (F : Finset ℕ) (u : ℕ) : ways {x} F u ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq
  obtain ⟨⟨ha,_⟩,hp'⟩ := mem_solutions.mp hp
  obtain ⟨⟨hc,_⟩,hq'⟩ := mem_solutions.mp hq
  simp only [mem_singleton] at ha hc
  change a+b=u at hp'
  change c+d=u at hq'
  simp only [Prod.mk.injEq]; omega

lemma attach (x : ℕ) (F : Finset ℕ) (u : ℕ) :
    load (insert x F) u ≤ load F u + if fan F x u then 1 else 0 := by
  have ha : ways (insert x F) (insert x F) u ≤
      ways {x} (insert x F) u + (ways {x} F u + ways F F u) := by
    calc
      _ = ways ({x} ∪ F) (insert x F) u := by rw [singleton_union]
      _ ≤ _ := by
        apply (ways_union_left _ _ _ _).trans
        apply Nat.add_le_add_left
        rw [ways_comm F,← singleton_union]
        exact ways_union_left _ _ _ _
  unfold load
  split
  · have := one x (insert x F) u
    have := one x F u
    omega
  · next h =>
      have hz : ways {x} (insert x F) u = 0 := by
        apply ways_zero
        intro a ha b hb he
        rw [mem_singleton.mp ha] at he
        exact h ⟨b,hb,he⟩
      have hm := ways_mono (D := {x}) Subset.rfl (subset_insert x F) u
      omega

lemma debit (ht : t ∈ R) (hx : x ≤ t) (hd : ¬∃ u, fan F x u ∧ fan F (t-x) u) (u : ℕ) :
    score (plant F t x) (R \ {t}) u ≤ score F R u +
      if contact F t x u then 1 else 0 := by
  have ha := attach x F u
  have hb := attach (t-x) (insert x F) u
  have he (h : fan (insert x F) (t-x) u) : u=t ∨ fan F (t-x) u := by
    obtain ⟨a,ha,he⟩ := h
    rcases mem_insert.mp ha with h|h
    · exact .inr ⟨a,mem_insert.mpr (.inl h),he⟩
    rcases mem_insert.mp h with h|h
    · omega
    · exact .inr ⟨a,mem_insert_of_mem h,he⟩
  have hn : ¬ (fan F x u ∧ fan F (t-x) u) := fun h => hd ⟨_,h⟩
  unfold score plant contact
  simp only [Set.mem_sdiff,Set.mem_singleton_iff]
  by_cases hu : u=t
  · subst u
    simp only [ht,not_true_eq_false,and_false,ite_false,ite_true]
    split_ifs at ha hb ⊢ <;> first | omega | grind
  · simp only [hu, not_false_eq_true,and_true]
    split_ifs at ha hb ⊢ <;> first | omega | grind

end Erdos749.Hearth
