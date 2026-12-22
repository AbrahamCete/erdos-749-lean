import Erdos749.CoralFlat

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

theorem square_bound {G H : Type} [AddCommGroup G] [AddCommGroup H] {X : Finset G}
    {Y : Finset H} (hx : Bound X X B) (hy : Bound Y Y C) :
    Bound (X ×ˢ Y) (X ×ˢ Y) (B*C) := by
  intro t
  have he : meet (X ×ˢ Y) (X ×ˢ Y) t ⊆ meet X X t.1 ×ˢ meet Y Y t.2 := by
    intro w hw
    obtain ⟨hl,hr⟩ := mem_meet.mp hw
    obtain ⟨a,b⟩ := mem_product.mp hl
    obtain ⟨c,d⟩ := mem_product.mp hr
    exact mem_product.mpr ⟨mem_meet.mpr ⟨a,c⟩,mem_meet.mpr ⟨b,d⟩⟩
  apply (card_le_card he).trans
  rw [card_product]; exact Nat.mul_le_mul (hx _) (hy _)

def plate (X : Finset (ZMod R × ZMod M)) :=
  spreadBy ({0,-↑R} : Finset (ZMod (R*M))) (pad X)

variable [NeZero R] [NeZero M]

theorem plate_cover {X : Finset (ZMod R × ZMod M)} (h : Covers X X) :
    Covers (plate X) (plate X) := by
  intro t
  obtain ⟨x,hx,y,hy,he⟩ := h (unroll t)
  obtain ⟨c,hc,h'⟩ := flat_sum x y
  rw [he,down] at h'
  refine ⟨flat x,Trident.spread_mem.mpr ⟨0,mem_insert_self ..,by rw [sub_zero]; exact mem_image_of_mem _ hx⟩,flat y + (-↑(R*c):ZMod (R*M)),
    Trident.spread_mem.mpr ⟨-↑(R*c),?_,by rw [add_sub_cancel_right]; exact mem_image_of_mem _ hy⟩,by rw [← add_assoc,h',add_neg_cancel_right]⟩
  rcases mem_insert.mp hc with rfl|hc
  · simp
  · simp [mem_singleton.mp hc]

theorem plate_bound {X : Finset (ZMod R × ZMod M)} (h : Bound X X B) :
    Bound (plate X) (plate X) (8*B) := by
  rw [show 8*B=2*(2*(2*B)) by ring]
  exact Trident.spread_bound (pad_bound h) ((card_insert_le ..).trans (by simp))

theorem plate_mixed {X Y : Finset (ZMod R × ZMod M)} (h : Bound X Y B) :
    Bound (pad X) (plate Y) (4*B) := by
  intro z
  exact (Trident.spread_limit (pad_bound h) _ z).trans
    ((Nat.mul_le_mul_right _ ((card_insert_le ..).trans (show _ ≤ 2 by simp))).trans_eq
      (by ring))

lemma low_phase (hl : L ∣ R) (t : ZMod R × ZMod M) :
    sectionAt L (flat t) = sectionAt L t.1 := by
  unfold flat sectionAt
  rw [ZMod.val_natCast_of_lt (flat_lt t),Nat.cast_add,Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff R L).mpr hl,zero_mul,add_zero]

lemma low_tail (t : ZMod R × ZMod M) :
    sectionAt (R*L) (flat t) = flat (t.1,sectionAt L t.2) := by
  unfold sectionAt flat
  rw [ZMod.val_natCast_of_lt (flat_lt t)]
  dsimp only
  rw [ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq t.2.val L).symm.mul_left' R
    |>.add_left t.1.val)

lemma low_start (hl : L ∣ R) (X : Finset (ZMod R)) (Y : Finset (ZMod M)) (hy : Y.Nonempty) :
    low L (pad (X ×ˢ Y)) = low L X := by
  ext u
  rw [low,pad,image_image,low]
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨x.1,(mem_product.mp hx).1,(low_phase hl x).symm⟩
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy⟩ := hy
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,low_phase hl _⟩

lemma low_finish (X : Finset (ZMod R)) (Y : Finset (ZMod M)) :
    low (R*L) (pad (X ×ˢ Y)) = pad (X ×ˢ low L Y) := by
  ext u
  rw [low,pad,image_image,pad]
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨a,b⟩ := mem_product.mp hx
    exact mem_image.mpr ⟨_,mem_product.mpr ⟨a,mem_image_of_mem _ b⟩,(low_tail (L := L) x).symm⟩
  · intro hu
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change y ∈ low L Y at hy
    change x ∈ X at hx
    obtain ⟨z,hz,he⟩ := mem_image.mp hy
    subst y
    exact mem_image.mpr ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,low_tail (L := L) _⟩

end Erdos749.Coral
