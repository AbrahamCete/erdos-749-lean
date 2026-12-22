import Erdos749.NarrowsSeam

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

lemma of_old (he : epoch l + 1 = epoch n)
    (hl : Mature l) (hf : frontier l = cove l)
    (hg : frontier n = 0) : grain l i = grain n i := by
  rw [grain_old (hg ▸ Nat.zero_le _ : frontier n ≤ i),basePitch,cross_cove he]
  rcases lt_or_ge i (cove l) with hi|hi
  · rw [grain_new (hi.trans_eq hf.symm),max_eq_left (pitch_mono hi.le)]
    rfl
  rw [immutable hl hi,max_eq_right (pitch_mono hi)]

lemma no_span (h : ¬Moving n) : span n = 0 := ite_eq_right h
lemma no_place (h : ¬Moving n) : place n = lo n := ite_eq_right h
lemma no_tip (h : ¬Moving n) : tip n = lo n := by rw [tip,no_place h,no_span h,add_zero]
lemma no_opening (h : ¬Moving n) : opening n = lo n := by rw [opening,no_span h,add_zero]

namespace Short
variable (h : Short l n) (hl : Mature l) (hn : Mature n)
include h hl hn

lemma sync : (¬Moving l ∧ ¬Moving n) ∨ (lo l = lo n ∧ batch l = batch n) := by
  rcases earlier_epoch h.1 (h.half hn) with he|he
  · rcases same_batch h he hl hn with hb|hb
    · exact Or.inr ⟨by rw [lo,lo,same_pitch he],hb⟩
    exact Or.inl ⟨post_still hb.2.1,pre_still hb.2.2⟩
  have hh := old_last h he hl hn
  exact Or.inl ⟨post_still hh.2.1,pre_still hh.2.2.2⟩

lemma same_body (hi : Body l i) : grain l i = grain n i := by
  rcases earlier_epoch h.1 (h.half hn) with he|he
  · have hh : i < frontier l ↔ i < frontier n := by
      rcases same_batch h he hl hn with hb|hb
      · rcases sync_batch h he hb with hf|⟨hf,hg,hm⟩
        · rw [hf]
        rw [hf,hg]
        rcases hm with hm|hm
        · have hs := hi.2.2
          rw [tip,place,span,ite_eq_left hm,ite_eq_left hm] at hs
          omega
        have := divisor (pitch_batch l) (pitch_lo l) hm
        have := hi.1
        omega
      rw [frontier,ite_eq_left hb.2.1,hb.1,pre_frontier hb.2.2]
    simp only [grain,hh,newPitch,basePitch,cove,prior,he]
  have hh := old_last h he hl hn
  exact of_old he hl (by rw [frontier,ite_eq_left hh.2.1,hh.1])
    (by rw [pre_frontier hh.2.2.2,hh.2.2.1])

lemma packed (h₁ : i < min (opening l) (opening n)) :
    (i < lo l ∧ i < lo n) ∨
    (lo l = lo n ∧ place l = place n ∧ lo l ≤ i) := by
  rcases h.sync hl hn with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [no_opening hu,no_opening hv] at h₁
    exact Or.inl (lt_min_iff.mp h₁)
  rcases lt_or_ge i (lo l) with he|he
  · exact Or.inl ⟨he,he.trans_eq hu⟩
  have hm : Moving l := by by_contra ht;rw [no_opening ht] at h₁;omega
  have hk : Moving n := by by_contra ht;rw [no_opening ht] at h₁;omega
  exact Or.inr ⟨hu, by rw [place,place,ite_eq_left hm,ite_eq_left hk,hv],he⟩

lemma crossing : cove n ≤ edge l := by
  have hh := h.half hn
  have he := hn.cove_bound
  have hv := hl.high
  rw [high_def] at hv
  norm_num at he
  omega

end Short

end Erdos749.Narrows
