import Erdos749.FaultResults

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

/-- Two disjoint copies of a surviving set, not just a repeated
difference with possibly overlapping endpoints. -/
structure Frame (F G : Finset ℕ) (d : ℕ) : Prop where
  pos : 0 < d
  left : G ⊆ F
  right : ∀ x ∈ G, x+d ∈ F
  apart : ∀ x ∈ G, x+d ∉ G

lemma Frame.double (fr : Frame F G d) (t : ℕ) :
    2 * ways G G t ≤ ways F F (t+d) := by
  let f (z : Bool × Pair) := if z.1 then (z.2.1+d,z.2.2) else (z.2.1,z.2.2+d)
  rw [← show (univ : Finset Bool).card = 2 by simp,ways,← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨b,x,y⟩ h
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp (mem_product.mp h).2
    change x+y = t at he
    cases b
    · exact mem_solutions.mpr ⟨⟨fr.left hx,fr.right _ hy⟩,by simp [f,←he,add_assoc]⟩
    · exact mem_solutions.mpr ⟨⟨fr.right _ hx,fr.left hy⟩,by simp [f,←he,add_right_comm]⟩
  · rintro ⟨b,x,y⟩ h ⟨a,u,v⟩ g H
    have hx : x ∈ G := (mem_solutions.mp (mem_product.mp h).2).1.1
    have hu : u ∈ G := (mem_solutions.mp (mem_product.mp g).2).1.1
    cases b <;> cases a <;> simp [f] at H ⊢
    · exact H
    · exact (fr.apart _ hu (H.1 ▸ hx)).elim
    · exact (fr.apart _ hx (H.1.symm ▸ hu)).elim
    · exact H

theorem Frame.height (fr : Frame F G d) :
    2 * Fault.height G ≤ Fault.height F := by
  obtain ⟨t,ht⟩ := at_height G
  exact (Nat.mul_le_mul_left _ ht).trans ((fr.double t).trans (le_height ..))

def lane (F : Finset ℕ) (d i : ℕ) := F.filter fun x => x/d % 2 = i

lemma lane_frame {X : Finset ℕ} (h : X ⊆ F) (hd : 0 < d)
    (ht : ∀ x ∈ X, x+d ∈ F) (i : ℕ) : Frame F (lane X d i) d := by
  refine ⟨hd,(filter_subset ..).trans h,fun x hx => ht _ (mem_filter.mp hx).1,?_⟩
  intro x hx hh
  have he := (mem_filter.mp hh).2
  rw [Nat.add_div_right _ hd] at he
  have hc := (mem_filter.mp hx).2
  omega

lemma lane_choice (F : Finset ℕ) (d : ℕ) :
    ∃ i, F.card ≤ 2*(lane F d i).card := by
  have hs : F ⊆ lane F d 0 ∪ lane F d 1 := by
    intro x hx
    rcases Nat.mod_two_eq_zero_or_one (x/d) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have hc := (card_le_card hs).trans (card_union_le ..)
  by_cases h : (lane F d 0).card ≤ (lane F d 1).card
  · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

end Erdos749.Basalt
