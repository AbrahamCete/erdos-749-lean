import Erdos749.ShoalFibre

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

def Near (l n : ℕ) := (lane n).b ≤ l ∧ l < n

lemma Near.spot (h : Near l n) : (lane n).b ∈ spots l :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨high_mono h.2.le,h.1⟩,high_edge _⟩

/-- Only the immediate preceding cluster lacks an exponential saving.
All other near clusters can be priced separately. -/
def saving (n l : ℕ) := if l+run l = n then 0 else purse n ^ 560

def rim (n l : ℕ) := min (lane n).b (wall (slot (lane l).b + 16))

lemma rim_le (n l : ℕ) : rim n l ≤ (lane n).b := min_le_left ..

lemma rim_lower (h : Near l n) : (lane l).b ≤ rim n l :=
  le_min (high_mono h.2.le) ((show (lane l).b ≤ wall (slot (lane l).b) from (high_edge l).ge).trans
    (wall_mono.monotone (Nat.le_add_right ..)))

lemma rim_in (h : Near l n) : rim n l ∈ spots l :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨rim_lower h,(rim_le n l).trans h.1⟩,
    (high_edge n).min (wall_edge _)⟩

lemma rim_size (h : Near l n) : rim n l-(lane l).b ≤ 16*pitch n := by
  let i := slot (lane l).b
  let j := slot (rim n l)
  have he : wall i = (lane l).b := high_edge _
  have hf : wall j = rim n l := (mem_filter.mp (rim_in h)).2
  have hb : i ≤ j := slot_mono (rim_lower h)
  have hl : j ≤ i+16 := (slot_mono (min_le_right ..)).trans (slot_wall _).le
  have ht := wall_upper i (j-i)
  rw [Nat.add_sub_of_le hb,hf,he] at ht
  have hz := Nat.mul_le_mul (by omega : j-i ≤ 16)
    (pitch_mono ((rim_le n l).trans (lane n).right))
  omega

set_option exponentiation.threshold 2048 in
lemma budget (hn : Mature n) (hl : Mature l) (sn : Start n) (sl : Start l) (h : Near l n) :
    (lane n).a+(l-rim n l)+run l+saving n l ≤ (lane n).width := by
  have hh : l+run l+saving n l ≤ n := by
    unfold saving
    split
    · omega
    rename_i hu
    have := spaced' sl sn h.2 hu
    have ht := Nat.le_of_dvd (run_pos l) (past_run hn ((hn.crossing h.1).trans (lane l).right))
    have := (Nat.pow_le_pow_right (purse_pos n) (by decide : 560 ≤ 600)).trans ht
    omega
  have hd : run l + saving n l ≤ 2*pitch n := by
    have hw := (Nat.le_of_dvd (run_pos n) (run_dvd h.2.le)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_of_dvd (pitch_pos n) (run_half hn)))
    have hh := (Nat.pow_le_pow_right (purse_pos n) (by decide : 560 ≤ 1000)).trans hn.reserve
    unfold saving
    split <;> omega
  have hr := rim_le n l
  have hv := h.1
  unfold Lane.width
  rw [rim]
  rcases le_total (lane n).b (wall (slot (lane l).b+16)) with he|he
  · rw [min_eq_left he];omega
  rw [min_eq_right he]
  have hw := wall_lower (slot (lane l).b) 16
  rw [show wall (slot (lane l).b)=(lane l).b from high_edge _] at hw
  have hi := strip_gap hl.started h.2.le
  have hx := pitch_ratio (hn.high.trans (Nat.mul_le_mul_left _ h.1))
  have hy := pitch_ratio hl.high
  omega

def fill (n : ℕ) (w : Word (lane l).width)
    (q : Word ((lane n).a-(lane l).a) × ℕ) :=
  Splice.join (lane n).width
    (Splice.join (lane n).a ((lane l).low w) q.1)
    (Splice.join (n-(lane n).b) ((lane l).endAt (lane n).b w) (q.2:Word (n-l)))

lemma fill_eq (h : Near l n) (y : ℕ) :
    fill (l := l) n ((lane l).front y)
      (Splice.cut (lane l).a (lane n).a y, y/4^l) = (lane n).front y := by
  have he : Splice.join (lane n).a (y:Word (lane l).a)
      (Splice.cut (lane l).a (lane n).a y) = (y:Word (lane n).a) := by
    have hh := cut_join (Nat.zero_le _) (low_mono h.2.le) y
    rw [cut_zero,cut_zero] at hh
    exact hh
  dsimp only [fill]
  rw [Lane.low_val, he, (lane l).end_val (high_mono h.2.le) h.1]
  exact congrArg (Splice.join (lane n).width (y:Word (lane n).a))
    (cut_join h.1 h.2.le y)

end Erdos749.Shoal
