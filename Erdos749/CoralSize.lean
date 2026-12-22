import Erdos749.CoralSection

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

lemma volume {G : Type} [AddCommGroup G] {X : Finset G} (h : Bound X X B)
    (T : Finset G) (ht : ∀ x ∈ X, ∀ y ∈ X, x+y ∈ T) : X.card^2 ≤ T.card * B := by
  let f (z : G) := (meet X X z).image (fun x => (x,z-x))
  have hs : X ×ˢ X ⊆ T.biUnion f := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_biUnion.mpr ⟨x+y,ht x hx y hy,mem_image.mpr
      ⟨x,mem_meet.mpr ⟨hx,by simpa⟩,by simp⟩⟩
  rw [pow_two,← card_product]
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _
    (fun z _ => card_image_le.trans (h z)))

lemma ceiling [NeZero R] {X : Finset (ZMod R)} (h : Bound X X B) :
    X.card^2 ≤ R * B :=
  (volume h univ (by simp)).trans_eq (by rw [card_univ,ZMod.card])

lemma shadow [NeZero R] {X : Finset (ZMod R)} (hx : R ≤ X.card^2)
    (h : Bound X X B) (hl : L ∣ R) : L ≤ (low L X).card^2 * B := by
  obtain ⟨k,hk⟩ := hl
  have hn := NeZero.pos R
  have hL : 0 < L := Nat.pos_of_dvd_of_pos ⟨k,hk⟩ hn
  have hp : 0 < k := Nat.pos_of_dvd_of_pos ⟨L,hk.trans (Nat.mul_comm ..)⟩ hn
  let Y := low L X
  let f (i : ZMod L × ZMod L) (j : ℕ) := (↑((i.1+i.2).val + L*j) : ZMod R)
  let T := (Y ×ˢ Y).biUnion (fun i => (range k).image (f i))
  have hc : T.card ≤ Y.card^2 * k := by
    rw [pow_two,← card_product]
    exact card_biUnion_le_card_mul _ _ _ (fun i _ => card_image_le.trans (card_range _).le)
  have he (x : ZMod R) (hx : x ∈ X) (y : ZMod R) (hy : y ∈ X) : x+y ∈ T := by
    apply mem_biUnion.mpr
    refine ⟨(sectionAt L x,sectionAt L y),
      mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,
      mem_image.mpr ⟨(x+y).val/L,mem_range.mpr
        (Nat.div_lt_of_lt_mul ((x+y).val_lt.trans_eq hk)),?_⟩⟩
    dsimp only [f]
    rw [← section_add (show L ∣ R from ⟨k,hk⟩),sectionAt,
      ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← hk,mul_right_comm]
  exact hx.trans ((volume h T he).trans (Nat.mul_le_mul_right _ hc))

end Erdos749.Coral
