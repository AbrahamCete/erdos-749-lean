import Erdos749.SoundSilt
import Erdos749.SoundHem
import Erdos749.ReedLink

/-! Accounting for the mixed panels in the same draw as the historical
and internal tests. The price for their union is paid just once. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}
variable {K : Type} [Field K] [Fintype K] {N c : ℕ}
open Glass
variable {H : Place K h} {d : Dial K (period h)}

variable {X : I → I → Finset K}

def mixing (L : Finset I) (d : Dial K (period h)) (X : I → I → Finset K) : Strip I :=
  (h, (stockade L h).filter fun z =>
    z.1 = h ∧ z.2.2 < period h ∧ d.read z.2.2 ∈ L.biUnion (X z.2.1))

lemma mem_mixing {b : ℕ} : (v,i,b) ∈ (mixing L d X).2 ↔
    v=h ∧ i ∈ L ∧ b < period h ∧ d.read b ∈ L.biUnion (X i) := by
  simp only [mixing,mem_filter,mem_stockade]
  constructor
  · exact fun hz => ⟨hz.2.1,hz.1.2.1,hz.2.2⟩
  · rintro ⟨rfl,hi,hb,hx⟩
    exact ⟨⟨le_rfl,hi,hb.trans_le (Nat.sub_le ..)⟩,rfl,hb,hx⟩

lemma mixing_exact (hw : h ≤ w) : Exact L w (mixing L d X) := by
  constructor
  · rintro ⟨v,i,b⟩ hx
    obtain ⟨rfl,hi,hb,_⟩ := mem_mixing.mp hx
    exact mem_stockade.mpr ⟨hw,hi,hb.trans_le (Nat.sub_le ..)⟩
  · rintro ⟨v,i,b⟩ hx
    exact (mem_mixing.mp hx).1

lemma mixing_card (d : Dial K (period h)) (hs : ∀ i ∈ L, ∀ j ∈ L, #(X i j) ≤ u) :
    #(mixing L d X).2 ≤ #L * (#L * u) := by
  refine le_trans ?_ (mask_size hs).2
  refine card_le_card_of_injOn (fun z => (z.2.1,d.read z.2.2)) ?_ ?_
  · rintro ⟨v,i,b⟩ hx
    obtain ⟨_,hi,_,hx⟩ := mem_mixing.mp hx
    exact mem_filter.mpr ⟨mem_base.mpr ⟨hi,(d.unit b).ne_zero⟩,hx⟩
  · rintro ⟨v,i,b⟩ hx ⟨u,j,a⟩ hy he
    obtain ⟨rfl,_,hb,_⟩ := mem_mixing.mp hx
    obtain ⟨rfl,_,ha,_⟩ := mem_mixing.mp hy
    change (i,d.read b)=(j,d.read a) at he
    rw [(Prod.mk.inj he).1,d.within hb ha (Prod.mk.inj he).2]

def keys (d : Dial K (period h)) (S : WordSet I) (i : I) :=
  (ink S h h i).image d.read

lemma mixing_sum (S : WordSet I) (d : Dial K (period h))
    (ho : ∀ i ∈ L, ∀ j ∈ L, ∀ j' ∈ L, j ≠ j' → #(X i j ∩ X i j') ≤ u) :
    ∑ i ∈ L, ∑ j ∈ L, #(keys d S i ∩ X i j) ≤
      #(S ∩ (mixing L d X).2) + #L * (#L * #L * u) := by
  have he : Set.MapsTo (fun (x : Letter I) => x.2.1) ↑(S ∩ (mixing L d X).2) ↑L := by
    rintro ⟨v,i,b⟩ hx
    exact (mem_mixing.mp (mem_inter.mp hx).2).2.1
  rw [card_eq_sum_card_fiberwise he,← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i hi => (overhead_mask _ _ (ho i hi)).trans (Nat.add_le_add_right ?_ _)
  refine card_le_card_of_surjOn (fun x => d.read x.2.2) ?_
  intro z hz
  obtain ⟨hs,hx⟩ := mem_inter.mp hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
  obtain ⟨hb,hb'⟩ := mem_slice.mp hb
  simp only [span,↓reduceIte] at hb
  exact ⟨(h,i,b),mem_filter.mpr ⟨mem_inter.mpr ⟨hb',mem_mixing.mpr
    ⟨rfl,hi,hb,hx⟩⟩,rfl⟩,rfl⟩

end Erdos749.Sound
