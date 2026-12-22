import Erdos749.NarrowsMismatch
import Erdos749.NarrowsFleet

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

open Shoal (feeBits book cost)

set_option exponentiation.threshold 2048

lemma Mature.purse_big (h : Mature n) : 2^240 ≤ purse n :=
   Nat.pow_le_pow_right (by decide) (by have := h.late;omega)

lemma base_fee (h : Mature n) : feeBits ≤ basePitch n := by
  apply le_trans _ h.big_pitch
  exact ((by decide : feeBits ≤ 2^240).trans h.purse_big).trans
    ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (purse_pos n) (by decide)))

def Open (i : ℕ) := 4*(Dial.wheel 2)^49 ≤ 2^i

lemma opened (h : Mature n) (hi : basePitch n ≤ i) : Open i := by
  have hh := (Dial.wheel_size (by decide : 0<2)).1
  have hm : 4 ≤ (Dial.wheel 2)^52 := by
    have hu : 4 ≤ Dial.wheel 2 := (by decide : 4 ≤ 1024).trans hh
    exact hu.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right
      ((by decide : 0 < 4).trans_le hu) (by decide)))
  have hw : feeBits ≤ i := (base_fee h).trans hi
  exact (Nat.mul_le_mul_right _ hm).trans ((pow_add _ 52 49).symm.le.trans
    (cost.trans (Nat.pow_le_pow_right (by decide) hw)))

def shelf (i : ℕ) (hi : Open i) := Classical.choice (book (by decide : 0<2) hi)

def guide (n i : ℕ) : Finset (Finset (Word (i))) :=
  if hi : Open i then (shelf i hi).entry (tone n) else {∅}

lemma guide_eq (h : Mature n) (hi : basePitch n ≤ i) : guide n i =
    (shelf i (opened h hi)).entry (tone n) :=
  dite_eq_left (opened h hi)

lemma guide_exists (n i : ℕ) : (guide n i).Nonempty := by
  unfold guide
  split
  · rename_i h
    obtain ⟨_,hu,_⟩ := (shelf i h).basis (tone n) 0
    exact ⟨_,hu⟩
  exact singleton_nonempty _

lemma guide_cap (h : Mature n) (g : Mature l) (hi : basePitch n ≤ i) (hj : basePitch l ≤ i)
    {U V : Finset (Word (i))} (hu : U ∈ guide n i) (hv : V ∈ guide l i) :
    Bound U V (if tone n = tone l then 2 else 1) := by
  rw [guide_eq h hi] at hu
  rw [guide_eq g hj] at hv
  exact (shelf i (opened h hi)).cap _ _ _ hu _ hv

/-- All clashes are paid for except at the unique preceding start. -/
def clash (n l : ℕ) := if tone n = tone l then purse n else 1

lemma clash_one (n l : ℕ) : 1 ≤ clash n l := by
  unfold clash
  split
  · exact purse_one n
  exact le_rfl

lemma clash_small (n l : ℕ) : clash n l ≤ purse n := by
  unfold clash
  split
  · exact le_rfl
  exact purse_one n

lemma free (h : Mature n) (g : Start l) (he : l+run l = n) : clash n l = 1 :=
  ite_eq_right (tone_next h g he)

end Erdos749.Narrows
