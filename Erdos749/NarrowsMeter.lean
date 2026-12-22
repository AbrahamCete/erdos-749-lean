import Erdos749.NarrowsDigits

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

variable {E Y Z : Finset ℕ} {V : Word n}

def left (E : Finset ℕ) (i : ℕ) := (E.filter (i ≤ ·)).card

lemma left_all (E : Finset ℕ) (i : ℕ) : left E i ≤ E.card :=
  card_le_card (filter_subset _ _)
lemma left_le (h : i ≤ j) (E : Finset ℕ) : left E j ≤ left E i :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,h.trans (mem_filter.mp hx).2⟩)

lemma left_lt (h : i < j) (hi : i ∈ E) : left E j < left E i := by
  apply card_lt_card
  refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,h.le.trans (mem_filter.mp hx).2⟩,?_⟩
  intro hs
  exact h.not_ge (mem_filter.mp (hs (mem_filter.mpr ⟨hi,le_rfl⟩))).2

def fare (n l : ℕ) := if tone n = tone l then 2 else 1

lemma fare_pos (n l : ℕ) : 0 < fare n l := by unfold fare;split <;> decide

def meter (n l K : ℕ) (E : Finset ℕ) (i : ℕ) :=
  fare n l ^ left (sites n) i * 4 ^ left E i * K

lemma meter_large (n l i K : ℕ) (E : Finset ℕ) : K ≤ meter n l K E i :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos (fare_pos n l) _) (by positivity))

lemma meter_top (h : Mature n) (l i K : ℕ) (E : Finset ℕ) :
    meter n l K E i ≤ clash n l * 4^E.card * K := by
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) (left_all E i))
  unfold fare clash
  split
  · exact (Nat.pow_le_pow_right (by decide) (left_all _ _)).trans (sites_small h)
  simp

lemma meter_le (h : i ≤ j) :
    meter n l K E j ≤ meter n l K E i :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (fare_pos ..) (left_le h _))
    (Nat.pow_le_pow_right (by decide) (left_le h _)))

lemma meter_site (h : i < j) (hi : Site n i) :
    fare n l * meter n l K E j ≤ meter n l K E i := by
  unfold meter
  rw [← mul_assoc,← mul_assoc,← pow_succ']
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (fare_pos ..) (left_lt h (mem_sites.mpr hi)))
    (Nat.pow_le_pow_right (by decide) (left_le h.le _))

lemma meter_waste (hi : i ∈ E) :
    4 * meter n l K E (i+1) ≤ meter n l K E i := by
  unfold meter
  rw [← mul_assoc,mul_left_comm,← pow_succ']
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (fare_pos ..) (left_le (Nat.le_succ _) _))
    (Nat.pow_le_pow_right (by decide) (left_lt (Nat.lt_succ_self _) hi))

end Erdos749.Narrows
