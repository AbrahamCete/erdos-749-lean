import Erdos749.CanyonRoll

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable [NeZero P] [NeZero R] {X U : Finset (ZMod P)} {Y V : Finset (ZMod R)}

lemma climb (z : ZMod (P*R)) {a b : ZMod P} (he : a+b = low P R z) :
    ∃ c : ZMod R, ∀ x y : ZMod R, x+y = c → encode (a,x)+encode (b,y) = z := by
  let w : ZMod (P*R) := z - (a.val : ZMod (P*R)) - b.val
  have hw : low P R w = 0 := by
    unfold w
    rw [bottom,map_sub,map_sub,map_natCast,map_natCast,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,← bottom,← he]
    abel
  refine ⟨high P R w,fun x y h => ?_⟩
  have hc : x.val+y.val ≡ (high P R w).val [MOD R] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h)
  have hc' := (ZMod.natCast_eq_natCast_iff ..).mpr (hc.mul_left' P)
  have hh : encode (a,x)+encode (b,y) =
      (a.val : ZMod (P*R))+b.val+encode (low P R w,high P R w) := by
    rw [hw]
    simp only [encode,ZMod.val_zero,zero_add,← hc']
    rw [Nat.cast_add,Nat.cast_add,Nat.mul_add,Nat.cast_add]
    abel
  rw [hh,encode_split]
  unfold w
  abel

theorem reach (h : Page.Covers X U) (g : Page.Covers Y V)
    (σ τ : ZMod P → ZMod R) : Page.Covers (wheel X Y σ) (wheel U V τ) := by
  intro z
  obtain ⟨a,ha,b,hb,he⟩ := h (low P R z)
  obtain ⟨c,hc⟩ := climb z he
  obtain ⟨x,hx,y,hy,hw⟩ := g (c-(σ a+τ b))
  exact ⟨encode (a,x+σ a),mem_image.mpr ⟨_,in_rows.mpr ⟨ha,by simpa⟩,rfl⟩,
    encode (b,y+τ b),mem_image.mpr ⟨_,in_rows.mpr ⟨hb,by simpa⟩,rfl⟩,
    hc _ _ (by rw [add_add_add_comm,hw,sub_add_cancel])⟩

omit [NeZero P] [NeZero R] in
lemma wheel_sub (h : X ⊆ U) (g : Y ⊆ V) (w : ZMod P → ZMod R) :
    wheel X Y w ⊆ wheel U V w :=
  image_subset_image (Beacon.rows_sub h g w)

end Erdos749.Canyon
