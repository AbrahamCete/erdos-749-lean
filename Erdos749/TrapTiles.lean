import Erdos749.TrapAddresses

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {L : ℕ}

abbrev target (T : Item L) := Layout.center (width L) T

abbrev tile (F : Finset ℕ) := Layout.piece (P := book L) F (width L)

def shelf (F : Finset ℕ) (L : ℕ) := Layout.vault F (width L) (book L)

lemma Item.spec (T : Item L) : T.val ⊆ range (width L) ∧ T.val.card = L+2 ∧
    pattern (outside (2^L) (width L)) T.val := by
  obtain ⟨hh,hp⟩ := mem_filter.mp T.property
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hh
  exact ⟨ht,hc,hp⟩

lemma Item.small (T : Item L) (hx : a ∈ T.val) : a ≤ target T :=
  (mem_range.mp (T.spec.1 hx)).le.trans (Nat.le_add_left _ _)

lemma Item.rises (F : Finset ℕ) (T : Item L) : rising (tile F (some T)) :=
  reflected_rises T.spec.2.2 (fun _ hx => T.small hx)

lemma wide_enough (L : ℕ) : 2^L ≤ width L :=
  Nat.pow_le_pow_right (by decide) (by omega : L ≤ 65*L)

lemma book_fits (L : ℕ) : Layout.fits (book L) (width L) :=
  fun T ht => (Item.spec (L := L) ⟨T,ht⟩).1

lemma tile_cross (hf : F ⊆ range (2^L)) (T : Item L) :
    compatible F (tile F (some T)) 2 :=
  (enclosed hf (width L)).reflect T.spec.2.2 (fun _ hx => T.small hx)

lemma shelf_cap (hf : F ⊆ range (2^L)) (hc : 4 ≤ c) (hd : ∀ n, ways F F n ≤ c) :
    ∀ n, ways (shelf F L) (shelf F L) n ≤ c := by
  refine Layout.cap (book_fits L) (hf.trans (range_mono (wide_enough L))) hc hd
    (tile_cross hf) (fun T U => ?_)
  exact oriented.mixed (Item.rises F T) (Item.rises F U) (fun _ _ _ _ _ _ _ _ => id)

lemma shelf_sub (F : Finset ℕ) (L : ℕ) : F ⊆ shelf F L := Layout.sub _ _ _

lemma shelf_freeze (hf : F ⊆ range (2^L)) : shelf F L ∩ range (2^L) = F :=
  Layout.freeze (book_fits L) hf (wide_enough L)

lemma shelf_range (hl : 0 < L) (hf : F ⊆ range (2^L)) : shelf F L ⊆ range (reach L) := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have hp := Layout.located (book_fits L) (hf.trans (range_mono (wide_enough L)))
  exact mem_range.mpr ((hp _ _ hi).2.trans_lt (start_small hl i))

lemma shelf_item (F : Finset ℕ) (T : Item L) (x : ℕ) (hx : x ∈ T.val) :
    target T-x ∈ shelf F L :=
  (Layout.realizes F (book_fits L) T hx).2

end Erdos749.Trap
