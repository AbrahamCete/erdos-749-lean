import Erdos749.LarchFixed

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Magnify a finite additive pattern into contiguous integer intervals.
Both possible carries out of the cyclic digit are absorbed in the high digit. -/

variable {S : Finset ℕ} {P : Finset (Word a)}

def pair (S : Finset ℕ) := S.image (·+1) ∪ S.image (·+2)

def slab (P : Finset (Word a)) (S : Finset ℕ) :=
  Fjord.join P (pair S) (fun _ => 0)

lemma ways_move (S : Finset ℕ) (u v t : ℕ) :
    ways (S.image (·+u)) (S.image (·+v)) t ≤ ways S S (t-(u+v)) := by
  let f (z : Pair) : Pair := (z.1+u,z.2+v)
  refine (card_le_card (t:=(solutions S S (t-(u+v))).image f) ?_).trans card_image_le
  rintro ⟨x,y⟩ hz
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
  dsimp only at hx hy he
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨(x,y),mem_solutions.mpr ⟨⟨hx',hy'⟩,by dsimp only; omega⟩,rfl⟩

lemma pair_ways (hs : ∀ t, ways S S t ≤ K) (t : ℕ) :
    ways (pair S) (pair S) t ≤ 4*K := by
  have hh (u : ℕ) : ways (S.image (·+u)) (pair S) t ≤ K+K :=
    (ways_union ..).trans (Nat.add_le_add
      ((ways_move ..).trans (hs _)) ((ways_move ..).trans (hs _)))
  exact (ways_union_left ..).trans ((Nat.add_le_add (hh 1) (hh 2)).trans (by omega))

lemma same (hp : Deck C P) (hs : ∀ t, ways S S t ≤ K) (t : ℕ) :
    ways (slab P S) (slab P S) t ≤ C*(4*K) := by
  apply (join_ways ..).trans
  exact (sum_le_card_nsmul _ _ _ (fun _ _ => pair_ways hs _)).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hp.self _))

lemma place {p : Word a} (hp : p ∈ P) (hx : x ∈ S) (hd : i = 1 ∨ i = 2) :
    Fjord.attach p (x+i) ∈ slab P S := by
  apply Fjord.mem_join.mpr
  refine ⟨p,hp,x+i,?_,rfl⟩
  rcases hd with rfl|rfl
  · exact mem_union_left _ (mem_image_of_mem _ hx)
  exact mem_union_right _ (mem_image_of_mem _ hx)

/-- Every individual represented high digit expands to a full interval
of length exactly 4^a. No assumptions on the other high digits. -/
theorem fill (hp : Deck C P) (hx : x ∈ S) (hy : y ∈ S) (hz : z < 4^a) :
    ∃ u ∈ slab P S, ∃ v ∈ slab P S, u+v = z + 4^a*(x+y+3) := by
  obtain ⟨p,hp,q,hq,he⟩ := hp.cover (z:Word a)
  have he' : (p.val+q.val)%4^a=z := by
    have := (ZMod.natCast_eq_natCast_iff (p.val+q.val) z (4^a)).mp
      (by rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]; exact he)
    exact Eq.trans this (Nat.mod_eq_of_lt hz)
  let c := (p.val+q.val)/4^a
  have hc : c < 2 := by
    rw [show c = _ from rfl, Nat.div_lt_iff_lt_mul (by positivity)]
    have := ZMod.val_lt p; have := ZMod.val_lt q
    omega
  have h₁ : z+4^a*c=p.val+q.val := by rw [← he']; exact Nat.mod_add_div ..
  refine ⟨_,place hp hx (i:=1) (Or.inl rfl),_,place hq hy (i:=2-c) (by interval_cases c <;> decide),?_⟩
  rw [attach_add,← h₁,add_assoc,← mul_add,show c+(x+1+(y+(2-c)))=x+y+3 by omega]

lemma extent (hs : ∀ x ∈ S, x+3 ≤ 4^v) (hz : z ∈ slab P S) :
    4^a ≤ z ∧ z < 4^(a+v) := by
  obtain ⟨p,_,u,hu,rfl⟩ := Fjord.mem_join.mp hz
  have h : 1 ≤ u ∧ u+1 ≤ 4^v := by
    rcases mem_union.mp hu with h|h <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp h <;>
      have := hs x hx <;> omega
  have h₁ := Nat.mul_le_mul_left (4^a) h.2
  have h₂ := Nat.le_mul_of_pos_right (4^a) h.1
  have := ZMod.val_lt p
  rw [mul_add,mul_one] at h₁
  rw [Fjord.attach,pow_add,add_zero]
  omega

lemma slab_card (hp : Deck C P) (hs : 2*S.card ≤ 2^v) :
    (slab P S).card ≤ C*2^(a+v) := by
  refine card_image_le.trans ?_
  have h : (pair S).card ≤ 2^v := (card_union_le ..).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  rw [card_product,pow_add,← mul_assoc]
  exact Nat.mul_le_mul hp.size h

end Erdos749.Grove
