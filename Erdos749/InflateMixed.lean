import Erdos749.InflateHoles

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime]

/-!
A previously constructed set in [0,2p) has at most 24 mixed
representations with an arbitrarily large inflated cluster.
-/

variable {D : Finset ℕ} {n a b : ℕ}

lemma possible_rows {q : ℕ} (h : 0 < q) (ha : a < q) (he : a+b=n) :
    b/q ∈ ({n/q,n/q-1} : Finset ℕ) := by
  have hh := two_carries a b h
  rw [he,Nat.div_eq_of_lt ha,zero_add] at hh
  rw [mem_insert,mem_singleton]
  rcases hh with hh|hh
  · exact Or.inl hh.symm
  · exact Or.inr (by rw [hh,Nat.add_sub_cancel])

lemma mixed_trace (hD : D ⊆ range (2*p)) (a : ZMod p) (n : ℕ) :
    ways D (traceSet a) n ≤ 2 := by
  have hp := prime_pos (p := p)
  apply le_trans _ (card_le_two (a := n/(2*p)) (b := n/(2*p)-1))
  refine card_le_card_of_injOn (fun z : Pair => z.2/(2*p)) ?_ ?_
  · intro z hz
    obtain ⟨⟨hx,_⟩,he⟩ := mem_solutions.mp hz
    exact possible_rows (by omega) (mem_range.mp (hD hx)) he
  · intro z hz w hw he
    obtain ⟨⟨_,hx⟩,hs⟩ := mem_solutions.mp hz
    obtain ⟨⟨_,hy⟩,ht⟩ := mem_solutions.mp hw
    have hh := trace_inverse hx
    dsimp only at he
    rw [he,trace_inverse hy] at hh
    exact Prod.ext (by omega) hh.symm

lemma mixed_digit (hD : D ⊆ range (2*p)) (L : Slopes p) (n : ℕ) :
    ways D (digit L) n ≤ 12 := by
  apply (ways_biUnion _ _ _ _).trans
  have hh (a : ZMod p) (_ : a ∈ L.T) : ways D (doubled a) n ≤ 4 :=
    (ways_union _ _ _ _).trans
      (Nat.add_le_add (mixed_trace hD _ _) (ways_translate (mixed_trace hD _) _ _))
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ L.card

lemma mixed_bound (hD : D ⊆ range (2*p)) (L : Slopes p) (E : Finset ℕ) (n : ℕ) :
    ways D (inflate L E) n ≤ 24 := by
  let I : Finset ℕ := {n/modulus p,n/modulus p-1}
  have hh : solutions D (inflate L E) n ⊆ solutions D (inflate L I) n := by
    intro z hz
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
    have hb : z.1 < modulus p := (mem_range.mp (hD hx)).trans_le le_mod
    exact mem_solutions.mpr ⟨⟨hx,mem_inflate.mpr ⟨(mem_inflate.mp hy).1,
      possible_rows mod_pos hb he⟩⟩,he⟩
  apply (card_le_card hh).trans
  apply (ways_biUnion D (fun d => translate (digit L) (modulus p*d)) I n).trans
  apply (sum_le_sum (s := I) fun d _ => ways_translate (mixed_digit hD L) (modulus p*d) n).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ card_le_two

end Erdos749.Packets.Lift
