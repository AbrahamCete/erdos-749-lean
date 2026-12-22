import Erdos749.NarrowsVisible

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

abbrev Excess (s t : ℕ) := Word (extra s t)
def addon (s t : ℕ) (X : Hand t) : Excess s t := top (visible s t) (extra s t) X
def panel (s a b w : ℕ) (u : Mark s) :=
  univ.filter fun X : Word w =>
    ∀ i ∈ sites s, a ≤ i → i + grain s i ≤ b →
      digit (i-a) (grain s i) X.val ∈ ribbon s u i

def patch (s t : ℕ) (u : Mark s) :=
  panel s (extension s t) (extension s t + extra s t) (extra s t) u

lemma extra_nil (h : (desk t).a ≤ (desk s).a) :
    extra s t = 0 := by rw [extra,visible,min_eq_right h,Nat.sub_self]

namespace Paired
variable (h : Paired s t)
include h

lemma origins (ht : (desk s).a < (desk t).a) :
    visible s t = lo s ∧ lo s ≤ extension s t ∧
    pitch s ∣ extension s t ∧ pitch s ∣ (extension s t + extra s t) ∧
    extension s t + extra s t ≤ cove t := by
  obtain ⟨hs,hg⟩ := h.divided ht
  have hv : visible s t = lo s := by rw [visible,min_eq_left ht.le,h.src.mask,no_opening hs]
  refine ⟨hv,?_⟩
  rcases hg with ⟨hn,hl⟩|⟨hn,he⟩
  · have hh : s ≤ t := le_of_not_gt fun hu => hl.not_ge (lo_mono hu.le)
    have hb : (desk t).a = lo t := h.tgt.mask.trans (no_opening hn)
    have hv' : extension s t = lo s := ite_eq_right (by simp [hn])
    rw [hv',← hv,extra_width,hb,hv]
    exact ⟨le_rfl,pitch_lo _,(pitch_dvd hh).trans (pitch_lo _),h.tgt.low_mask.trans h.tgt.field⟩
  have hp : pitch s = pitch t := by unfold lo at he;omega
  have hb : extra s t = span t := by
    rw [extra,hv,he,h.tgt.mask,opening,Nat.add_sub_cancel_left]
  rw [extension,ite_eq_left (And.intro ht hn),hp,he,hb]
  exact ⟨lo_place _,pitch_place _,pitch_tip _,h.tgt.tip_end⟩

lemma additional : Segment s (extension s t) (extension s t+extra s t) := by
  rcases lt_or_ge (desk s).a (desk t).a with ht|ht
  · obtain ⟨_,hg,hp,he,hb⟩ := h.origins ht
    have hh := hb.trans h.coast
    have hs := (h.divided ht).1
    have hu := hh.trans (edge_le s)
    refine ⟨Nat.le_add_right ..,(grain_dvd h.src ((Nat.le_add_right ..).trans hu)).trans hp,
      (grain_dvd h.src hu).trans he,?_⟩
    intro i hl h'
    exact ⟨hg.trans hl,h'.trans_le hh,Or.inr (by rw [no_tip hs];exact hg.trans hl)⟩
  rw [extra_nil ht,add_zero,extension,ite_eq_right (by simp [ht.not_gt])]
  exact ⟨le_rfl,h.src.align_lo,h.src.align_lo,fun _ hl hu => False.elim (hu.not_ge hl)⟩

lemma no_turn (hl : extension s t ≤ i) (hu : i < extension s t+extra s t) : ¬Guard s i := by
  rcases lt_or_ge (desk s).a (desk t).a with ht|ht
  · exact low_unguarded h.tgt (hu.trans_le (h.origins ht).2.2.2.2) h.half
  rw [extra_nil ht,add_zero] at hu
  exact False.elim (hu.not_ge hl)

lemma addon_eq (y : ℕ) :
    addon s t (hand t y) = digit (extension s t) (extra s t) y := by
  rcases lt_or_ge (desk s).a (desk t).a with ht|ht
  · have hv := (h.origins ht).1
    rcases (h.divided ht).2 with ⟨hn,_⟩|⟨hn,he⟩
    · have he : extension s t = lo s := ite_eq_right (by simp [hn])
      have hh : hand t y = (y:Word (desk t).a) := by
        have hg := hand_lo h.tgt y
        have hu : (desk t).a = lo t := h.tgt.mask.trans (no_opening hn)
        exact (ZMod.natCast_zmod_val _).symm.trans (cast_down hu.le hg)
      rw [addon,hh,top_cast (extra_width _ _).le,he,hv]
      rfl
    have hg : extra s t = tip t-place t := by
      rw [extra,hv,he,h.tgt.mask,opening,tip,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    rw [addon,extension,ite_eq_left (And.intro ht hn),hv,he]
    have hh := hand_gap h.tgt y
    unfold Splice.cut at hh
    rw [← hg] at hh
    exact hh
  change top _ _ _ = _
  rw [extra_nil ht]
  unfold top digit
  rw [ZMod.natCast_eq_natCast_iff',pow_zero,Nat.mod_one,Nat.mod_one]

end Paired

lemma patch_size (h : Paired s t) (u : Mark s) :
    (patch s t u).card ≤ 2^extra s t := by
  have hh := strip_card h.src h.additional u
  change (panel s (extension s t) (extension s t + extra s t)
    (extension s t + extra s t - extension s t) u).card ≤ _ at hh
  rw [Nat.add_sub_cancel_left] at hh
  exact hh

lemma patch_mem (h : Paired s t) {u : Mark s} (hx : Seen (chart s) u x) :
    addon s t (hand t x) ∈ patch s t u := by
  rw [h.addon_eq]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i hi hl hu
  have he := crop_digit hl hu x
  unfold Splice.cut at he
  rw [Nat.add_sub_cancel_left] at he
  rw [show digit (extension s t) (extra s t) x =
    (↑(x/4^extension s t):Excess s t) by rfl,he]
  exact hx.crop hi (h.no_turn hl (by have := grain_pos s i;omega))

lemma addon_sum (h : Paired n l) {V : Word n} (y : ℕ) :
    ∃ e : Fin 2, addon n l (hand l (V-y).val) + addon n l (hand l y) +
      (e.val:Excess n l) = addon n l (hand l V.val) := by
  have ht : extension n l + extra n l ≤ n := by
    rcases lt_or_ge (desk n).a (desk l).a with hg|hg
    · exact (h.origins hg).2.2.2.2.trans (h.coast.trans (edge_le n))
    rw [extra_nil hg,add_zero,extension,ite_eq_right (by simp [hg.not_gt])]
    exact h.src.low_mask.trans (h.src.field.trans h.src.cove_le)
  obtain ⟨e,he,hc⟩ := cut_sum ht (Jetty.sum_val V y) (extension n l)
  unfold Splice.cut at hc
  rw [Nat.add_sub_cancel_left] at hc
  refine ⟨⟨e,he⟩,?_⟩
  rw [h.addon_eq,h.addon_eq,h.addon_eq]
  exact hc

end Erdos749.Narrows
