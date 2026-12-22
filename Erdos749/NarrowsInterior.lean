import Erdos749.NarrowsScout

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

lemma high_site (h : Mature n) (ha : cove n ≤ x) (hb : x < edge n) :
    ∃ i ∈ sites n, i ≤ x ∧ x < i+grain n i := by
  let i := wall (slot x)
  have hc : cove n ≤ i := le_trans (edge_cove n).ge (wall_mono.monotone (slot_mono ha))
  have hi : i ≤ x := wall_le x
  exact ⟨i,mem_sites.mpr ⟨high_body h hc (hi.trans_lt hb),.upper h hc (wall_edge _)⟩,hi,
    by rw [immutable h hc,show pitch i = pitch x from pitch_slot _]; exact border x⟩

set_option exponentiation.threshold 2048 in
lemma run_within (hn : Mature n) (h : l ≤ n) : run l ≤ pitch n := by
  rw [run_eq]
  exact ((Nat.pow_le_pow_right (purse_pos l) (by decide : 700 ≤ 1000)).trans
    (Nat.pow_le_pow_left (purse_mono h) 1000)).trans hn.reserve

lemma Long.run_lt (hd : Long l n) (hn : Mature n) : l+run l+1 ≤ n := by
  have hh := run_within hn hd.le
  have := pitch_pos n
  unfold Long at hd
  norm_num at hd
  omega

/-- All fresh high slots which a smaller house cannot touch, even with its suffix. -/
def Tested (l n i : ℕ) := Guard n i ∧ l+run l+1 ≤ i

def trial (l n : ℕ) := (sites n).filter (Tested l n)

def startTest (l n : ℕ) := max (l+run l+1) (n/2+1) + pitch n
def stopTest (n : ℕ) := edge n - (2^26+1)*pitch n

lemma inside_trial (hn : Mature n) (l : ℕ) :
    Ico (startTest l n) (stopTest n) ⊆
      (trial l n).biUnion (fun i => Ico i (i+grain n i)) := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  have hh := hn.cove_bound
  unfold startTest at ha
  unfold stopTest at hb
  norm_num at hh hb
  obtain ⟨i,hi,hu,hv⟩ := high_site hn (by omega : cove n ≤ x) (by omega)
  have := grain_le hn (mem_sites.mp hi).lt.le
  refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,?_,by omega⟩,mem_Ico.mpr ⟨hu,hv⟩⟩
  unfold Guard
  norm_num
  omega

lemma trial_total (hn : Mature n) (hd : Long l n) :
    n-l ≤ 4 * ∑ i ∈ trial l n, grain n i := by
  have hh := (card_le_card (inside_trial hn l)).trans card_biUnion_le
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left] at hh
  have := run_within hn hd.le
  have ht := strip_small n
  have := pitch_pos n
  rw [Timber.lag_eq] at ht
  unfold startTest stopTest at hh
  unfold Long at hd
  norm_num at hh ht hd
  omega

end Erdos749.Narrows
