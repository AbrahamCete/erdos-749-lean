import Erdos749.EstuaryMargin

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

/-- Position-by-position induction with no hypotheses on the type of the
symbols inside a column; in particular this also works for the lower key. -/
lemma chase (hn : Mature n) (h : Segment n a b) {X Y : Word m}
    (hs : ∀ i, i ∈ sites n → a ≤ i → i < b → bot (i-a) X = bot (i-a) Y →
      digit (i-a) (grain n i) X.val = digit (i-a) (grain n i) Y.val) :
    bot (b-a) X = bot (b-a) Y := by
  suffices hh : ∀ i, a ≤ i → Segment n i b → bot (i-a) X = bot (i-a) Y →
      bot (b-a) X = bot (b-a) Y by
    exact hh a le_rfl h (by rw [Nat.sub_self]; rw [bot,bot,ZMod.natCast_eq_natCast_iff',pow_zero,Nat.mod_one,Nat.mod_one])
  intro i hi hg hx
  induction r : b-i using Nat.strong_induction_on generalizing i with
  | h r ih =>
    rcases hg.le.eq_or_lt with he|hu
    · rwa [he] at hx
    have hh := grain_pos n i
    have ht := hg.right hn hu
    apply ih (b-(i+grain n i)) (by omega) (i+grain n i) (by omega) (hg.tail hn hu) _ rfl
    rw [show i+grain n i-a=i-a+grain n i by omega]
    exact digit_ext (show (X.val:Word (i-a))=Y.val from hx)
      (hs _ (mem_sites.mpr (hg.site hu)) hi hu hx)

lemma chase_all (hn : Mature n) (h : Segment n a b) {X Y : Word (b-a)}
    (hs : ∀ i, i ∈ sites n → a ≤ i → i < b → bot (i-a) X = bot (i-a) Y →
      digit (i-a) (grain n i) X.val = digit (i-a) (grain n i) Y.val) :
    X = Y := by
  simpa only [bot,ZMod.natCast_zmod_val] using chase hn h hs

abbrev Bodies (n : ℕ) := First n × Second n
def space (n : ℕ) := (place n-lo n)+(Narrows.edge n-tip n)
def footprint (n : ℕ) := ∑ i ∈ sites n, grain n i

lemma bodies_card (n : ℕ) : Fintype.card (Bodies n) = 4^space n := by
  rw [Fintype.card_prod,word_card,word_card,space,pow_add]

lemma credits_card (n : ℕ) : Fintype.card (Credits n) = 4^footprint n := by
  unfold Credits
  rw [Fintype.card_pi]
  simp_rw [word_card]
  rw [Finset.prod_pow_eq_pow_sum,footprint]
  congr 1
  exact sum_attach _ _

lemma inside (hn : Mature n) : footprint n ≤ space n := by
  let J := fun i : ℕ => Ico i (i+grain n i)
  have he (i j : ℕ) (hi : i ∈ sites n) (hj : j ∈ sites n) (hu : i < j) : Disjoint (J i) (J j) := by
    have hh := grid_stop hn (mem_sites.mp hi).2 (mem_sites.mp hj).2 hu
    exact disjoint_left.mpr fun x hx hy => (mem_Ico.mp hx).2.not_ge
      (hh.trans (mem_Ico.mp hy).1)
  have hd : (↑(sites n) : Set ℕ).PairwiseDisjoint J := by
    intro i hi j hj hij
    rcases hij.lt_or_gt with h|h
    · exact he i j hi hj h
    exact (he j i hj hi h).symm
  have hh : (sites n).biUnion J ⊆ Ico (lo n) (place n) ∪ Ico (tip n) (Narrows.edge n) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hx
    have hs := mem_sites.mp hi
    rcases hs.1.2.2 with hg|hg
    · exact mem_union_left _ (mem_Ico.mpr ⟨hs.1.1.trans hl,hu.trans_le
        (grid_stop hn hs.2 hn.align_place hg)⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨hg.trans hl,hu.trans_le (hs.end_le hn)⟩)
  have hu := (card_le_card hh).trans (card_union_le ..)
  rw [card_biUnion hd] at hu
  simpa only [footprint,space,J,Nat.card_Ico,Nat.add_sub_cancel_left] using hu

lemma space_front (hn : Mature n) : space n + (desk n).width = n := by
  have ha := lo_place n
  have hb := place_tip n
  have hc := hn.tip_end.trans hn.cove_edge
  have hd := edge_le n
  rw [space,Lane.width,← hn.wing,desk_high]
  omega

end Erdos749.Estuary
