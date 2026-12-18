import Erdos749.Packet
import Mathlib.NumberTheory.Bertrand
import Erdos749.MixedLower

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
A history may occupy an arbitrarily large interval. For a graph inside
[0,Q), projecting the history modulo Q creates just two possible carries
at any target and cannot collapse two witnesses at that target.
-/

variable {P p s k Q A K : ℕ} {D S : Finset ℕ}

def fold (D : Finset ℕ) (Q : ℕ) := D.image (·%Q)

lemma fold_range (hq : 0 < Q) : fold D Q ⊆ range Q := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hq)

lemma carry {a b : ℕ} (hb : b < Q) :
    a%Q+b = (a+b)%Q ∨ a%Q+b = (a+b)%Q+Q := by
  rw [Nat.add_mod a b Q,Nat.mod_eq_of_lt hb]
  by_cases hh : a%Q+b < Q
  · exact .inl (Nat.mod_eq_of_lt hh).symm
  · have := Nat.mod_lt a (by omega : 0 < Q)
    rw [Nat.mod_eq_sub_mod (by omega : Q ≤ a%Q+b),
      Nat.mod_eq_of_lt (by omega : a%Q+b-Q < Q)]
    exact .inr (by omega)

lemma folded_ways (hs : S ⊆ range Q) (h : ∀ n, ways (fold D Q) S n < k) (n : ℕ) :
    ways D S n ≤ 2*k := by
  let U := solutions (fold D Q) S
  refine le_trans (b := (U (n%Q) ∪ U (n%Q+Q)).card) ?_ ?_
  · refine card_le_card_of_injOn (fun p => (p.1%Q,p.2)) ?_ ?_
    · intro p hp
      obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hp
      have hh := carry (a := p.1) (mem_range.mp (hs hy))
      rw [he] at hh
      have hu : p.1%Q ∈ fold D Q := mem_image_of_mem _ hx
      rcases hh with hh | hh
      · exact mem_union_left _ (mem_solutions.mpr ⟨⟨hu,hy⟩,hh⟩)
      · exact mem_union_right _ (mem_solutions.mpr ⟨⟨hu,hy⟩,hh⟩)
    · intro p hp t ht h
      have := (mem_solutions.mp hp).2
      have := (mem_solutions.mp ht).2
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (h _).le (h _).le)

lemma unfolded_packet (hs : S ⊆ range Q) (h : ∀ n, ways (fold D Q) S n < k)
    (K n : ℕ) : ways D (packet S Q K) n ≤ 4*k*K := by
  refine (ways_biUnion _ _ _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range K, (2*k+2*k) := by
      exact sum_le_sum fun _ _ => (ways_union _ _ _ _).trans
        (Nat.add_le_add (ways_translate (folded_ways hs h) _ _)
          (ways_translate (folded_ways hs h) _ _))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring

end Erdos749.Mixed
