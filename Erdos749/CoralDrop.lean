import Erdos749.CoralShine

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

lemma trans_eq {G : Type} [AddCommGroup G] [DecidableEq G] (X U : Finset G) :
    X+U = spreadBy U X := by
  ext x
  rw [Trident.spread_mem]
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    exact ⟨z,hz,by simpa⟩
  · rintro ⟨z,hz,h⟩
    exact mem_add.mpr ⟨x-z,h,z,hz,sub_add_cancel ..⟩

lemma enlarge {G : Type} [AddCommGroup G] [DecidableEq G] {U X : Finset G} (h : Bound X X B)
    (hu : U.card ≤ m) : Bound (X+U) (X+U) (m*(m*B)) := by
  rw [trans_eq];exact Trident.spread_bound h hu

lemma enlarge_mixed {G : Type} [AddCommGroup G] [DecidableEq G] {U X Y : Finset G} (h : Bound X Y B)
    (hu : U.card ≤ m) : Bound (X+U) Y (m*B) := by
  intro z
  rw [trans_eq,Harbor.mixed_symm]
  have hs : Bound Y X B := fun z => by rw [Harbor.mixed_symm];exact h z
  exact (Trident.spread_limit hs U z).trans (Nat.mul_le_mul_right _ hu)

variable [NeZero R]

lemma drop_add (h : L ∣ R) (X U : Finset (ZMod R)) :
    low L (X+U) = low L X + low L U := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,u,hu,rfl⟩ := mem_add.mp hy
    exact mem_add.mpr ⟨sectionAt L z,mem_image_of_mem _ hz,
      sectionAt L u,mem_image_of_mem _ hu,(section_add h z u).symm⟩
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨u+v,mem_add.mpr ⟨u,hu,v,hv,rfl⟩,section_add h u v⟩

lemma drop_density {X : Finset (ZMod R)} (hd : L ∣ R) (h : k * (R - X.card) ≤ R) :
    k * (L - (low L X).card) ≤ L := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w :=
    Nat.pos_of_dvd_of_pos ⟨L,hw.trans (Nat.mul_comm ..)⟩ (NeZero.pos _)
  let Y := low L X
  let f (z : ZMod L) (j : ℕ) := (↑(z.val + L*j) : ZMod R)
  have he : X ⊆ Y.biUnion (fun z => (range w).image (f z)) := by
    intro x hx
    apply mem_biUnion.mpr
    refine ⟨sectionAt L x,mem_image_of_mem _ hx,mem_image.mpr
      ⟨x.val/L,mem_range.mpr (Nat.div_lt_of_lt_mul (x.val_lt.trans_eq hw)),?_⟩⟩
    dsimp only [f,sectionAt]
    rw [ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]
  have hc : X.card ≤ Y.card * w :=
    (card_le_card he).trans (card_biUnion_le_card_mul _ _ _
      (fun z _ => card_image_le.trans (card_range _).le))
  apply Nat.le_of_mul_le_mul_right _ hw'
  rw [mul_assoc,Nat.sub_mul,← hw]
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hc R)).trans h

end Erdos749.Coral
