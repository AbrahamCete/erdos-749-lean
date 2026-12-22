import Erdos749.NarrowsMeter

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

/-- The mask recursion pays only for genuine patch choices and unmasked
exceptional digits. A change of mask does not demand an extra carry. -/
structure Walk (l n a t : ℕ) (E Y : Finset ℕ) : Prop where
  stop : ∀ i, a ≤ i → i < t → Match l n i → Aligned n i → i + grain n i ≤ t
  common : ∀ i, a ≤ i → i < t → Match l n i → Aligned n i → ∀ Z ⊆ Y, Fixed i Z →
    (Z.image (digit i (grain n i))).card ≤ fare n l
  single : ∀ i, a ≤ i → i < t → ¬ Match l n i → i ∉ E → Same Y (digit i 1)

lemma Walk.advance (hl : Mature l) (hn : Mature n) (hw : Walk l n a t E Y)
    (ht : Limit t K Y) (hi : a ≤ i) (hu : i ≤ t)
    (ha : Match l n i → Aligned n i) : Limit i (meter n l K E i) Y := by
  induction r : t-i using Nat.strong_induction_on generalizing i with
  | h m ih =>
  intro Z hz hf
  rcases hu.eq_or_lt with he|hu
  · subst i
    exact (ht _ hz hf).trans (meter_large ..)
  by_cases hm : Match l n i
  · have hs : Site n i := ⟨hm.2.1,ha hm⟩
    have hu' := hw.stop i hi hu hm hs.2
    have hh := grain_pos n i
    have hb := ih (t-(i+grain n i)) (by omega) (by omega) hu' (fun _ => grid_next hn hs.2) rfl
    exact ((hb.mono hz).step hf).trans
      ((Nat.mul_le_mul_right _ (hw.common i hi hu hm hs.2 Z hz hf)).trans
        (meter_site (by omega) hs))
  have hb := ih (t-(i+1)) (by omega) (by omega) hu (fun hg => hg.enter hl hn hm) rfl
  by_cases hg : i ∈ E
  · have hh : (Z.image (digit i 1)).card ≤ 4 := by
      exact card_le_univ _ |>.trans (by rw [word_card];decide)
    exact ((hb.mono hz).step hf).trans
      ((Nat.mul_le_mul_right _ hh).trans (meter_waste hg))
  exact (hb Z hz (hf.one ((hw.single i hi hu hm hg).mono hz))).trans
    (meter_le (Nat.le_succ _))

lemma Walk.price (hl : Mature l) (hn : Mature n) (hw : Walk l n a t E Y)
    (ht : Limit t K Y) (hu : a ≤ t) (ha : Match l n a → Aligned n a) (hf : Fixed a Y) :
    Y.card ≤ clash n l * 4^E.card * K :=
  (hw.advance hl hn ht le_rfl hu ha Y (Subset.refl _) hf).trans (meter_top hn ..)

lemma trivial_low (Y : Finset ℕ) : Fixed 0 Y := by
  intro _ _ _ _
  rw [ZMod.natCast_eq_natCast_iff',pow_zero,Nat.mod_one,Nat.mod_one]

lemma zero_entry : Match l n 0 → Aligned n 0 := fun _ => dvd_zero _

end Erdos749.Narrows
