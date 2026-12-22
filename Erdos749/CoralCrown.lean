import Erdos749.CoralAlternation

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

def fee (R : ℕ) : Finset (Room R) :=
  ({0,1} : Finset (ZMod R)) ×ˢ ({0,1,2,3} : Finset (ZMod R))

lemma fee_card (R : ℕ) : (fee R).card ≤ 8 := by
  rw [fee,card_product]
  exact Nat.mul_le_mul ((card_insert_le ..).trans (show _ ≤ 2 by simp))
    ((card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (show _ ≤ 2 by simp))))))

lemma adjust [NeZero R] (h : 2 ∣ R) (h4 : 4 ∣ R) (z : Room R) :
    ∃ f ∈ fee R, hue h (z-f).1 = 1 ∧ hue h (z-f).2 = 0 ∧ (z-f).2 ≠ 0 := by
  have two : (2 : ZMod R) ≠ 0 := by
    intro he
    have H := congrArg (ZMod.castHom h4 (ZMod 4)) he
    rw [map_ofNat,map_zero] at H
    exact (by decide : (2 : ZMod 4) ≠ 0) H
  have alt (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  obtain ⟨i,hi,hu⟩ : ∃ i ∈ ({0,1} : Finset (ZMod R)), hue h (z.1-i) = 1 := by
    rcases alt (hue h z.1) with hz|hz
    · exact ⟨1,by simp,by rw [map_sub,map_one,hz]; decide⟩
    · exact ⟨0,by simp,by rwa [sub_zero]⟩
  obtain ⟨j,hj,hv,hn⟩ : ∃ j ∈ ({0,1,2,3} : Finset (ZMod R)), hue h (z.2-j) = 0 ∧ z.2-j ≠ 0 := by
    obtain ⟨a,ha,he⟩ : ∃ a ∈ ({0,1} : Finset (ZMod R)), hue h (z.2-a) = 0 := by
      rcases alt (hue h z.2) with hz|hz
      · exact ⟨0,by simp,by rwa [sub_zero]⟩
      · exact ⟨1,by simp,by rw [map_sub,map_one,hz,sub_self]⟩
    by_cases hz : z.2-a = 0
    · have h' := sub_eq_zero.mp hz
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨2,by simp,by rw [h',map_sub,map_ofNat,map_zero]; decide,by simpa [h']⟩
      · rw [mem_singleton.mp ha] at h'
        exact ⟨3,by simp,by rw [map_sub,map_ofNat,h',map_one]; decide,by
          rw [h', show (1 : ZMod R)-3 = -(2:ZMod R) by ring]; simpa⟩
    · exact ⟨a,by simp at ha ⊢; tauto,he,hz⟩
  exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,hu,hv,hn⟩

namespace Cyclic
variable [NeZero R] (c : Cyclic m R) (h : 2 ∣ R)

lemma cover_sign {i j : ZMod R} (hi : hue h i = 1) (hj : hue h j = 0)
    (a : Bool) (x : Room R)
    (hl : c.w x.1+c.w x.2 = 1)
    (hr : c.w (x.1-flip a i)+c.w (x.2-j) = 1) (hx : color h x = 0) :
    ∃ u ∈ c.rim h, (i,j) - u ∈ c.rim h := by
  let u := (flip a x.1,x.2)
  have hc : color h u = 0 := by simpa only [color,u,hue_flip] using hx
  refine ⟨u,c.into_rim h (a := a) (b := false) ((c.mem_cut h).mpr
    ⟨by simpa only [u,flip_flip,show ∀ z : ZMod R, flip false z = z from fun _ => rfl] using hl,
      hc⟩), c.into_rim h (a := !a) (b := true) ((c.mem_cut h).mpr ⟨?_,?_⟩)⟩
  · have he : flip (!a) (i - flip a x.1) = x.1-flip a i := by
      cases a <;> simp [flip,sub_eq_add_neg,add_comm]
    simpa only [u,Prod.fst_sub,Prod.snd_sub,he,show ∀ z : ZMod R, flip true z = -z
      from fun _ => rfl,neg_sub] using hr
  · change hue h (i-u.1) + hue h (j-u.2) = 1
    rw [map_sub,map_sub,hi,hj,show 1-hue h u.1+(0-hue h u.2) = 1 - color h u
      by unfold color; abel,hc,sub_zero]

end Cyclic

end Erdos749.Coral
