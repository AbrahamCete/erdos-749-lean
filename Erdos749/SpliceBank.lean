import Erdos749.SplicePort

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

section
variable {G I : Type} [AddCommGroup G] [Fintype I] {s t : Finset G}

def bank (s t : Finset G) (f : I → G) := univ.biUnion (fun i => meet s t (f i))

lemma bank_size (f : I → G) : (bank s t f).card ≤ ∑ i, mixed s t (f i) :=
  card_biUnion_le ..

lemma bank_bound (h : Bound s t m) (f : I → G) :
    (bank s t f).card ≤ Fintype.card I*m := by
  apply (bank_size f).trans
  simpa using sum_le_sum (s := univ) (fun i _ => h (f i))

lemma bank_plus {x y : G} {f : I → G} (hx : x ∈ s) (hy : y ∈ t) (h : ∃ i, x+y = f i) :
    x ∈ bank s t f := by
  obtain ⟨i,hi⟩ := h
  exact mem_biUnion.mpr ⟨_,mem_univ i,meet_plus hx hy hi⟩

end
namespace Lane

variable (D : Lane n)

theorem deck_bound {s s' : Finset (Word D.width)} {t t' : Finset (Word D.gap)}
    (hs : Bound s s' p) (ht : Bound t t' q) :
    Bound (D.deck s t) (D.deck s' t') (8*p*q) := by
  intro z
  let f (i : Ports) := D.front z.val - D.offset i
  let g (j : Fin 2) := D.body z.val - (j.val:Word D.gap)
  have he : (bank s s' f ×ˢ bank t t' g).card ≤ 8*p*q := by
    rw [card_product]
    apply (Nat.mul_le_mul (bank_bound hs f) (bank_bound ht g)).trans
    rw [port_card,Fintype.card_fin]
    exact le_of_eq (by ring)
  apply le_trans _ he
  apply card_le_card_of_injOn (fun x : Word n => (D.front x.val,D.body x.val))
  · intro x hx
    obtain ⟨hx',hy⟩ := mem_meet.mp hx
    obtain ⟨ha,hb⟩ := D.mem_deck.mp hx'
    obtain ⟨hc,hd⟩ := D.mem_deck.mp hy
    have hh : (x.val:Word n) + (z-x).val = (z.val:Word n) := by simp
    exact mem_product.mpr ⟨bank_plus ha hc (D.front_sum hh),bank_plus hb hd (D.body_sum hh)⟩
  · intro x _ y _ hxy
    simpa using D.eq (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)

end Lane

end Erdos749.Splice
