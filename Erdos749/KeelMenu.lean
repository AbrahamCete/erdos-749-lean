import Erdos749.KeelWin

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

def zones (n : ℕ) :=
  insert (center n) (((hops n).image (middleZone n)) ∪ (slots n).image (outer n))

lemma slots_length (h : Ready n L B) : (slots n).card ≤ n := by
  apply (slots_card n).trans
  rw [lag_eq]
  exact le_trans (by decide : 2^24+1 ≤ 10^8) (h.enough.trans (Ready.width_le n))

lemma zones_length (h : Ready n L B) : (zones n).card ≤ 2^(epoch n+3) := by
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ (card_union_le ..) |>.trans
  apply Nat.succ_le_succ (Nat.add_le_add (card_image_le.trans (Jetty.hops_length _))
    (card_image_le.trans (slots_length h))) |>.trans
  rw [show epoch n + 3 = epoch n+1+2 by omega, pow_add _ _ 2]
  have := epoch_gt n
  omega

lemma zones_good (h : Ready n L B) (hw : W ∈ zones n) : Good n W := by
  rcases mem_insert.mp hw with rfl|hw
  · exact center_good h
  rcases mem_union.mp hw with hm|ho
  · obtain ⟨_,hj,rfl⟩ := mem_image.mp hm
    exact middle_good h.old hj
  obtain ⟨_,hj,rfl⟩ := mem_image.mp ho
  exact outer_good h.old hj

def ordinary (F : Fleet) (n : ℕ) := office n ∪ (zones n).biUnion (options F n)

lemma included (F : Fleet) (h : W ∈ zones n) : options F n W ⊆ ordinary F n :=
  fun _ hw => mem_union_right _ (mem_biUnion.mpr ⟨_,h,hw⟩)

lemma option_number (h : Ready n L B) (F : Fleet) (hw : W ∈ zones n) :
    (options F n W).card ≤ 2^((lane n).width/20) := by
  refine (options_size F n W).trans ?_
  have hi := (copies_n h.old).trans (epoch_gt n).le
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans
  rw [← pow_succ',show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (by have := (zones_good h hw).depth; have := h.cheap; omega)

lemma ordinary_size (h : Ready n L B) (F : Fleet) :
    (ordinary F n).card ≤ 2^((lane n).width/14) := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (local_number _) ((card_biUnion_le_card_mul _ _ _
    (fun _ hw => option_number h F hw)).trans (Nat.mul_le_mul_right _ (zones_length h)))).trans
  rw [← pow_add]
  have hh := h.cheap
  let d := (lane n).width/14-1
  apply (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (show 3+5*(epoch n+1) ≤ d by
    unfold d;omega)) (Nat.pow_le_pow_right (by decide) (show epoch n + 3 +
    (lane n).width/20 ≤ d by unfold d;omega))).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold d;omega)

lemma option_cost (h : Ready n L B) (hF : earlier L F n)
    (hg : Good n W) {A : Finset (Word (lane n).width)} (hw : A ∈ options F n W) :
    A.card ≤ purse n ^ 5 * 2^((lane n).width-W.save) := by
  refine (options_price h.old hF hg hw).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ (purse n*purse n)*purse n^3 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by have := h.rich;omega) h.cash)
    _ = _ := by ring

lemma scale (h : Ready n L B) (hB : 0 < B) : Scale (lane n) (copies n) B :=
  ⟨h.old.low_pos,h.old.thin,h.old.lag_cost,h.ample,copies_pos n,
    (copies_le h.old).trans (h.funds.trans h.ample),by linarith [h.cost_le]⟩

lemma buy (h : Ready n L B) (hF : earlier L F n) (hB : 0 < B) :
    Sized (lane n).width (ordinary F n) ∅ := by
  refine ⟨ordinary_size h F,by simp,?_,by simp⟩
  intro A ha
  rcases mem_union.mp ha with ho|hu
  · exact (local_sizes h.old (scale h hB) ho).trans (Nat.pow_le_pow_right (by decide)
      (by have := h.old.thin; unfold Lane.bump;omega))
  obtain ⟨W,hw,ha⟩ := mem_biUnion.mp hu
  apply (option_cost h hF (zones_good h hw) ha).trans
  rw [purse,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;unfold bits;omega)

end Erdos749.Keel
