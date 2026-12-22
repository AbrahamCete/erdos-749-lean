import Erdos749.NarrowsHouse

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

/-- Only the immediate preceding cluster lacks an exponential saving.
All other near clusters can be priced separately. -/
def saving (n l : ℕ) := if l+run l = n then 0 else purse n ^ 560

def rim (n l : ℕ) := min (edge n) (wall (slot (edge l) + 16))

lemma rim_le (n l : ℕ) : rim n l ≤ (edge n) := min_le_left ..

lemma rim_lower (h : Near l n) : (edge l) ≤ rim n l :=
  le_min (high_mono h.2.le) ((show (edge l) ≤ wall (slot (edge l)) from (high_edge l).ge).trans
    (wall_mono.monotone (Nat.le_add_right ..)))

lemma rim_in (h : Near l n) : rim n l ∈ spots l :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨rim_lower h,(rim_le n l).trans h.1⟩,
    (high_edge n).min (wall_edge _)⟩

lemma rim_size (h : Near l n) : rim n l-(edge l) ≤ 16*pitch n := by
  let i := slot (edge l)
  let j := slot (rim n l)
  have he : wall i = (edge l) := high_edge _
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
    (desk n).a+(l-rim n l)+run l+saving n l ≤ (desk n).width := by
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
  rw [desk_high,rim]
  rcases le_total (edge n) (wall (slot (edge l)+16)) with he|he
  · rw [min_eq_left he];omega
  rw [min_eq_right he]
  have hw := wall_lower (slot (edge l)) 16
  rw [show wall (slot (edge l))=(edge l) from high_edge _] at hw
  have hi := strip_gap hl.started h.2.le
  have hx := pitch_ratio (hn.high.trans (Nat.mul_le_mul_left _ h.1))
  have hy := pitch_ratio hl.high
  rw [high_def,high_def] at hi
  rw [high_def] at hy
  omega


def fill (n : ℕ) (w : Face l) (q : Excess l n × ℕ) :=
  Splice.join (desk n).width
    (Splice.join (desk n).a (bot (visible l n) ((desk l).low w)) q.1)
    (Splice.join (n-edge n) ((desk l).endAt (edge n) w) (q.2:Word (n-l)))

lemma fill_eq (h : Near l n) (hl : Mature l) (hn : Mature n) (y : ℕ) :
    fill (l := l) n (face l y)
      (addon l n (hand n y),y/4^l) = face n y := by
  have he : Splice.join (desk n).a (bot (visible l n) (hand l y))
      (addon l n (hand n y)) = hand n y := by
    rw [(h.pair hl hn).along,addon,join_split (extra_width l n)]
  unfold fill
  dsimp only
  rw [face_low,he,face_end (edge_mono h.2.le) h.1]
  exact congrArg (Splice.join (desk n).width (hand n y))
    (cut_join h.1 h.2.le y)

end Erdos749.Narrows
