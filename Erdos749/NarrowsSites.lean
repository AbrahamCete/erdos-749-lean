import Erdos749.NarrowsGrid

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

lemma Aligned.lower (h : Mature n) (hx : x ≤ cove n) (hd : pitch n ∣ x) : Aligned n x :=
  (grain_dvd h (hx.trans h.cove_le)).trans hd

lemma Aligned.upper (h : Mature n) (hx : cove n ≤ x) (he : Edge x) : Aligned n x := by
  rw [Aligned, immutable h hx]
  exact power_edge he

lemma Aligned.into (h : Mature n) (hi : Aligned n i) : Edge i := by
  have ha := (ground_dvd h i).trans hi
  by_contra he
  have ht := wall_le i
  have hw : pitch i ∣ wall (slot i) := by simpa only [pitch_slot] using align (slot i)
  have := divisor hw ha (lt_of_le_of_ne ht he)
  exact (border i).not_ge this

namespace Mature
variable (h : Mature n)
include h

lemma cove_edge : cove n ≤ edge n :=
  le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) h.before_high

lemma align_lo : Aligned n (lo n) :=
  .lower h ((lo_place _).trans ((place_tip _).trans h.tip_end)) (pitch_lo _)

lemma align_place : Aligned n (place n) :=
  .lower h ((place_tip _).trans h.tip_end) (pitch_place _)

lemma align_tip : Aligned n (tip n) := .lower h h.tip_end (pitch_tip _)

lemma align_cove : Aligned n (cove n) := .lower h le_rfl h.cove_dvd

lemma align_edge : Aligned n (edge n) := .upper h h.cove_edge (high_edge n)

lemma align_frontier : Aligned n (frontier n) :=
  .lower h h.frontier_end (pitch_frontier n)

end Mature

def Body (n i : ℕ) := lo n ≤ i ∧ i < edge n ∧ (i < place n ∨ tip n ≤ i)

def Site (n i : ℕ) := Body n i ∧ Aligned n i

def sites (n : ℕ) := (range n).filter (Site n)

lemma Body.lt (h : Body n i) : i < n := h.2.1.trans_le (edge_le _)

lemma Site.lt (h : Site n i) : i < n := h.1.lt

lemma mem_sites : i ∈ sites n ↔ Site n i := by
  rw [sites,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨h.lt,h⟩⟩

lemma Site.end_le (h : Site n i) (hn : Mature n) : i+grain n i ≤ edge n :=
  grid_stop hn h.2 hn.align_edge h.1.2.1

lemma Site.right (h : Site n i) (hn : Mature n) : i+grain n i ≤ n :=
  (h.end_le hn).trans (edge_le _)

lemma Site.part (h : Site n i) (hn : Mature n) :
    i+grain n i ≤ place n ∨ tip n ≤ i := by
  rcases h.1.2.2 with he|he
  · exact Or.inl (grid_stop hn h.2 hn.align_place he)
  exact Or.inr he

lemma Site.within (h : Site n i) (hn : Mature n) (hl : i ≤ j) (hu : j < i+grain n i) :
    Body n j :=
  ⟨h.1.1.trans hl,hu.trans_le (h.end_le hn),
    (h.part hn).imp (fun hr => hu.trans_le hr) (fun hd => hd.trans hl)⟩

lemma site_step (hn : Mature n) (hi : Site n i) (hj : Site n j) (hlt : i < j) :
    i+grain n i ≤ j := grid_stop hn hi.2 hj.2 hlt

lemma aligned_entry (hn : Mature n) (h : Body n (i+1)) (h' : ¬ Body n i) :
    Aligned n (i+1) := by
  have he : i+1 = lo n ∨ i+1 = tip n := by unfold Body at *;omega
  rcases he with he|he
  · rw [he];exact hn.align_lo
  rw [he];exact hn.align_tip

/-- Count sites by the smallest pitch, rather than summing over epochs. -/
lemma sites_count (hn : Mature n) :
    (sites n).card ≤ 2^(band n+126) := by
  apply le_trans (b := (range (2^(band n+126))).card) _ (card_range _).le
  apply card_le_card_of_injOn (fun i => i/basePitch n)
  · intro i hi
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (show 0 < basePitch n from pitch_pos _)]
    apply (mem_sites.mp hi).lt.trans_le
    apply (pitch_lower n).le.trans
    apply (Nat.mul_le_mul_right _ hn.base_cost).trans
    rw [mul_right_comm,← pow_add,show 101+(band n+25)=band n+126 by omega]
  intro i hi j hj he
  have key (k) (hk : k ∈ sites n) : k/basePitch n*basePitch n = k :=
    Nat.div_mul_cancel ((grain_base ..).trans (mem_sites.mp hk).2)
  exact (key _ hi).symm.trans ((congrArg (· * basePitch n) he).trans (key _ hj))

lemma site_cost (hn : Mature n) : (sites n).card*Shoal.feeBits ≤ bits n := by
  apply (Nat.mul_le_mul_right _ (sites_count hn)).trans
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  rw [show Shoal.feeBits = 2^16 by rfl,show 1024=2^10 by rfl,← pow_add,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : band n+126+16+10 ≤ band n+256)).trans
    (tier_fits hn.first)

lemma sites_small (hn : Mature n) : 2^(sites n).card ≤ purse n := by
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < Shoal.feeBits)).trans (site_cost hn))

end Erdos749.Narrows
