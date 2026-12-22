import Erdos749.NarrowsSwath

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

def visible (s t : ℕ) := min (desk s).a (desk t).a
def extra (s t : ℕ) := (desk t).a - visible s t
def extension (s t : ℕ) := if (desk s).a < (desk t).a ∧ Moving t then place t else lo s

lemma vis_left (s t : ℕ) : visible s t ≤ (desk s).a := min_le_left ..
lemma vis_right (s t : ℕ) : visible s t ≤ (desk t).a := min_le_right ..
lemma vis_comm (s t : ℕ) : visible s t = visible t s := min_comm ..
lemma extra_width (s t : ℕ) : visible s t + extra s t = (desk t).a :=
  Nat.add_sub_of_le (vis_right ..)

structure Paired (s t : ℕ) : Prop where
  src : Mature s
  tgt : Mature t
  close : Short s t ∨ Short t s

lemma Near.pair (h : Near l n) (hl : Mature l) (hn : Mature n) : Paired l n :=
  ⟨hl,hn,Or.inl h.short⟩

namespace Paired
variable (h : Paired s t)
include h

lemma swap : Paired t s := ⟨h.tgt,h.src,h.close.symm⟩

lemma sync : (¬Moving s ∧ ¬Moving t) ∨ (lo s = lo t ∧ batch s = batch t) := by
  rcases h.close with hh|hh
  · exact hh.sync h.src h.tgt
  rcases hh.sync h.tgt h.src with hh|hh
  · exact Or.inl hh.symm
  exact Or.inr ⟨hh.1.symm,hh.2.symm⟩

lemma half : t ≤ 2*s := by
  rcases h.close with hh|hh
  · exact hh.half h.tgt
  exact hh.1.trans (by omega)

lemma coast : cove t ≤ edge s := by
  rcases h.close with hh|hh
  · exact hh.crossing h.src h.tgt
  exact (cove_mono hh.1).trans h.src.cove_edge

lemma divided (ht : (desk s).a < (desk t).a) :
    ¬Moving s ∧ ((¬Moving t ∧ lo s < lo t) ∨ (Moving t ∧ lo s = lo t)) := by
  rw [h.src.mask,h.tgt.mask] at ht
  rcases h.sync with ⟨hs,hu⟩|⟨hs,_⟩
  · rw [no_opening hs,no_opening hu] at ht
    exact ⟨hs,Or.inl ⟨hu,ht⟩⟩
  have he : pitch s = pitch t := by unfold lo at hs;omega
  unfold opening span at ht
  split_ifs at ht <;> first | exact ⟨by assumption,Or.inr ⟨by assumption,hs⟩⟩ | omega

lemma along (x : ℕ) : bot (visible s t) (hand s x) = bot (visible s t) (hand t x) := by
  have ht (n) (hn : Mature n) (he : visible s t ≤ lo n) :
      bot (visible s t) (hand n x) = (x:Word (visible s t)) := by
    rw [← bot_bot he hn.low_mask,hand_lo hn,bot_cast he]
  rcases h.sync with ⟨hs,hu⟩|⟨hs,hu⟩
  · have hh := vis_left s t
    have hg := vis_right s t
    rw [h.src.mask,no_opening hs] at hh
    rw [h.tgt.mask,no_opening hu] at hg
    rw [ht _ h.src hh,ht _ h.tgt hg]
  by_cases hv : visible s t ≤ lo s
  · rw [ht _ h.src hv,ht _ h.tgt (hv.trans_eq hs)]
  have hm : Moving s := by
    by_contra hm
    have := vis_left s t
    rw [h.src.mask,no_opening hm] at this
    omega
  have hm' : Moving t := by
    by_contra hm'
    have := vis_right s t
    rw [h.tgt.mask,no_opening hm'] at this
    omega
  have he : pitch s = pitch t := by unfold lo at hs;omega
  have hp : place s = place t := by rw [place,place,ite_eq_left hm,ite_eq_left hm',hu]
  have hg : span s = span t := by rw [span,span,ite_eq_left hm,ite_eq_left hm',he]
  have hw : (desk s).a = (desk t).a := by rw [h.src.mask,h.tgt.mask,opening,opening,hs,hg]
  unfold hand tip
  rw [hp,hg,hw,hs]

omit h in
lemma extra_bound : extra s t ≤ 9 * pitch t :=
  (Nat.sub_le ..).trans ((desk_low t).trans (open_le _))

lemma broad : (desk s).bump ≤ visible s t := by
  have ht := pitch_ratio h.swap.half
  have hh := h.src.low_mask
  have hu := h.tgt.low_mask
  have hw := (desk_low s).trans (open_le _)
  unfold lo at hh hu
  unfold Lane.bump visible
  omega

end Paired

end Erdos749.Narrows
