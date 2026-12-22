import Erdos749.NarrowsTurn

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

/-- The mask is packed as two nested two-strip words. Only the last
packing supplies the scale fed into the selector lemma. -/
abbrev inner (n : ℕ) : Lane (tip n) := ⟨lo n,place n,lo_place n,place_tip n⟩
abbrev desk (n : ℕ) : Lane n :=
  ⟨min (inner n).width (edge n),edge n,min_le_right ..,edge_le n⟩

lemma inner_width (n : ℕ) : (inner n).width = opening n := by
  simp [Lane.width,opening,tip]

lemma desk_high (n : ℕ) : (desk n).b = edge n := rfl
lemma desk_low (n : ℕ) : (desk n).a ≤ opening n :=
  (min_le_left ..).trans (inner_width n).le

lemma open_tip (n : ℕ) : opening n ≤ tip n := Nat.add_le_add_right (lo_place n) _

namespace Mature
variable (h : Mature n)
include h

lemma bend : (inner n).width = (desk n).a :=
  (min_eq_left ((inner_width n).le.trans
    ((open_tip n).trans (h.tip_end.trans h.cove_edge)))).symm

lemma mask : (desk n).a = opening n := h.bend.symm.trans (inner_width _)

lemma low_mask : lo n ≤ (desk n).a := by rw [h.mask];exact Nat.le_add_right ..

lemma mask_width : (desk n).width = width n := by rw [Lane.width,h.mask,desk_high,width]

lemma dw_min : 2^23 * pitch n ≤ (desk n).width :=
  h.width_lower'.trans h.mask_width.ge

lemma dw_reserve : purse n ^ 1000 ≤ (desk n).width :=
  h.width_reserve'.trans h.mask_width.ge

lemma dw_max : (desk n).width ≤ 2^25*pitch n := by
  rw [h.mask_width];exact width_upper'

lemma dw_thin : 5000*(desk n).a ≤ (desk n).width := by
  rw [h.mask_width,h.mask];exact h.opening_small

lemma dw_cost : (desk n).width ≤ 2^25*(desk n).a :=
  h.dw_max.trans (Nat.mul_le_mul_left _
    ((Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans h.low_mask))

lemma field : (desk n).a ≤ cove n :=
  h.mask.le.trans ((open_tip n).trans h.tip_end)

lemma wing : lo n + (tip n-place n) = (desk n).a := h.bend

omit h in
lemma lo_pos : 0 < lo n := Nat.mul_pos (by decide) (pitch_pos _)

end Mature

def hand (n x : ℕ) := Splice.join (desk n).a (x:Word (lo n)) (Splice.cut (place n) (tip n) x)
def face (n x : ℕ) := Splice.join (desk n).width (hand n x) (Splice.cut (edge n) n x)

lemma face_low (n x : ℕ) : (desk n).low (face n x) = hand n x :=
  bot_join (desk n).width_def _ _

lemma face_high (n x : ℕ) : (desk n).high (face n x) = Splice.cut (edge n) n x :=
  top_join (desk n).width_def _ _

lemma face_mid (h : b ≤ n) (x : ℕ) :
    (desk n).mid b (face n x) = Splice.cut (edge n) b x := by
  rw [Lane.mid,face_high]
  exact bottom (a:=edge n) h x

lemma face_end (ha : edge n ≤ b) (h : b ≤ n) (x : ℕ) :
    (desk n).endAt b (face n x) = Splice.cut b n x := by
  rw [Lane.endAt,face_high]
  exact upper ha h x

lemma hand_lo (h : Mature n) (x : ℕ) : bot (lo n) (hand n x) = (x:Word (lo n)) :=
  bot_join h.wing _ _

lemma hand_gap (h : Mature n) (x : ℕ) :
    top (lo n) (tip n-place n) (hand n x) = Splice.cut (place n) (tip n) x :=
  top_join h.wing _ _

lemma face_cast (h : Mature n) (he : (x:Word n) = (y:Word n)) : face n x = face n y := by
  rw [face,face,hand,hand,cast_down (h.low_mask.trans (h.field.trans h.cove_le)) he,
    prefix_cut (h.tip_end.trans h.cove_le) he,prefix_cut le_rfl he]

lemma face_hand (he : face n x = face n y) : hand n x = hand n y := by
  rw [← face_low,← face_low,he]

lemma face_lo (h : Mature n) (he : face n x = face n y) : (x:Word (lo n)) = (y:Word (lo n)) := by
  rw [← hand_lo h,← hand_lo h,face_hand he]

lemma face_gap (h : Mature n) (he : face n x = face n y) :
    Splice.cut (place n) (tip n) x = Splice.cut (place n) (tip n) y := by
  rw [← hand_gap h,← hand_gap h,face_hand he]

lemma face_edge (he : face n x = face n y) :
    Splice.cut (edge n) n x = Splice.cut (edge n) n y := by
  rw [← face_high,← face_high,he]

lemma masked (h : Mature n) (hi : i < n) (hm : ¬ Body n i) (he : face n x = face n y) :
    digit i 1 x = digit i 1 y := by
  unfold Body at hm
  rcases lt_or_ge i (lo n) with hu|hu
  · exact cast_top (by omega : i+1 ≤ lo n) (face_lo h he)
  rcases lt_or_ge i (edge n) with hv|hv
  · exact contained (by omega) (by omega) (face_gap h he)
  exact contained hv hi (face_edge he)

end Erdos749.Narrows
