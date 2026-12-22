import Erdos749.NarrowsTraffic

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (desk n).width)}

def patrol (F : Fleet) (L n : ℕ) :=
  (range n).filter fun l => Near l n ∧ Start l ∧ Licensed (F l) L

lemma patrol_mem : l ∈ patrol F L n ↔ Near l n ∧ Start l ∧ Licensed (F l) L := by
  rw [patrol,mem_filter,mem_range]
  exact ⟨And.right,fun hh => ⟨hh.1.2,hh⟩⟩

lemma length_patrol (F : Fleet) (L n : ℕ) : (patrol F L n).card ≤ 2^(epoch n+3) :=
  (card_filter_le ..).trans ((card_range n).le.trans ((epoch_gt n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

def ordinary (A : Set ℕ) (F : Fleet) (L n : ℕ) :=
  office n ∪ (patrol F L n).biUnion fun l => options A (F l) n

lemma included (A : Set ℕ) (h : l ∈ patrol F L n) : options A (F l) n ⊆ ordinary A F L n :=
  fun _ hw => mem_union_right _ (mem_biUnion.mpr ⟨_,h,hw⟩)

lemma option_number (h : Ready n K L B) (A : Set ℕ) (hl : l ∈ patrol F L n) :
    (options A (F l) n).card ≤ 2^((desk n).width/20) := by
  apply (options_size ..).trans
  have hi := (copies_n h.old).trans (epoch_gt n).le
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans
  rw [← pow_succ',show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
  have hw := h.old.dw_min
  norm_num at hw
  exact Nat.pow_le_pow_right (by decide)
    (by have := slice_small (patrol_mem.mp hl).1; have := h.cheap; omega)

lemma ordinary_size (h : Ready n K L B) (A : Set ℕ) (F : Fleet) :
    (ordinary A F L n).card ≤ 2^((desk n).width/14) := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (local_number _) ((card_biUnion_le_card_mul _ _ _
    (fun _ hw => option_number h A hw)).trans (Nat.mul_le_mul_right _ (length_patrol F L n)))).trans
  rw [← pow_add]
  have hh := h.cheap
  let d := (desk n).width/14-1
  apply (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (show 3+5*(epoch n+1) ≤ d by
    unfold d;omega)) (Nat.pow_le_pow_right (by decide) (show epoch n + 3 +
    (desk n).width/20 ≤ d by unfold d;omega))).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold d;omega)

lemma option_cost (ha : Roof K A) (h : Ready n K L B) (sn : Start n)
    (hl : l ∈ patrol F L n) (hw : W ∈ options A (F l) n) :
    W.card ≤ purse n ^ 2 * 2^((desk n).width-saving n l) := by
  obtain ⟨ht,sl,hr⟩ := patrol_mem.mp hl
  apply (options_price ha h.old sn sl ht hr hw).trans
  rw [price,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.cash)

lemma buy (ha : Roof K A) (h : Ready n K L B) (sn : Start n) (F : Fleet) (hB : 0 < B) :
    Sized (desk n).width (ordinary A F L n) ∅ := by
  refine ⟨ordinary_size h A F,by simp,?_,by simp⟩
  intro E he
  rcases mem_union.mp he with ho|hu
  · exact (local_sizes (scale h hB) ho).trans (Nat.pow_le_pow_right (by decide)
      (by have := h.old.dw_thin; unfold Lane.bump;omega))
  obtain ⟨l,hl,he⟩ := mem_biUnion.mp hu
  apply (option_cost ha h sn hl he).trans
  rw [purse,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;unfold bits;omega)

end Erdos749.Narrows
