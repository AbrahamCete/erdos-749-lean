import Erdos749.NarrowsEdges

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

open Timber (lag lag_eq)

def edge (n : ℕ) := wall (slot n - lag)

lemma edge_le (n : ℕ) : edge n ≤ n :=
  (wall_mono.monotone (Nat.sub_le _ _)).trans (wall_le n)

def lane (n : ℕ) : Lane n :=
  ⟨min (8*pitch n) (edge n), edge n, min_le_right .., edge_le _⟩

lemma edge_mono : Monotone edge :=
  fun _ _ h => wall_mono.monotone (Nat.sub_le_sub_right (slot_mono h) _)

lemma low_mono : Monotone (fun n => (lane n).a) :=
  fun _ _ h => min_le_min (Nat.mul_le_mul_left 8 (pitch_mono h)) (edge_mono h)

lemma high_mono : Monotone (fun n => (lane n).b) := edge_mono

lemma high_def (n : ℕ) : (lane n).b = edge n := rfl
lemma low_le (n : ℕ) : (lane n).a ≤ 8*pitch n := min_le_left ..

lemma low_edge (n : ℕ) : Edge (lane n).a := by
  apply Edge.min _ (wall_edge _)
  rw [pitch,show 8 = 2^3 by decide, ← pow_add]
  exact Edge.of_pow _

lemma high_edge (n : ℕ) : Edge (lane n).b := wall_edge _

lemma lag_diff (hl : lag ≤ i) (h : i ≤ j) :
    wall (j-lag) - wall (i-lag) ≤ wall j - wall i := by
  have hh := wall_diff (Nat.sub_le i lag) (j-i)
  rw [Nat.add_sub_of_le h,show i-lag+(j-i)=j-lag by omega] at hh
  omega

lemma strip_gap (hl : lag ≤ slot l) (h : l ≤ n) :
    (lane n).b - (lane l).b ≤ n-l+pitch n := by
  apply (lag_diff hl (slot_mono h)).trans
  have := border l
  have := pitch_mono h
  have := wall_le n
  omega

lemma strip_small (n : ℕ) : n ≤ edge n + (lag+1)*pitch n := by
  let d := slot n - (slot n - lag)
  have he : slot n-lag + d = slot n := Nat.add_sub_of_le (Nat.sub_le ..)
  have hh := wall_upper (slot n-lag) d
  rw [he,pitch_slot] at hh
  have hd : d ≤ lag := by unfold d;omega
  have ht := Nat.mul_le_mul_right (pitch n) hd
  rw [Nat.add_mul,one_mul,edge]
  have := border n
  omega

lemma strip_large (h : lag ≤ slot n) : edge n + lag*pitch (edge n) ≤ n := by
  have hl := wall_lower (slot n - lag) lag
  rw [Nat.sub_add_cancel h] at hl
  exact hl.trans (wall_le n)

lemma strip_width (n : ℕ) : (lane n).width ≤ (lag+9)*pitch n := by
  rw [Lane.width,high_def,Nat.add_mul]
  have hs := strip_small n
  rw [Nat.add_mul] at hs
  have := low_le n
  omega

lemma power_eventually (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*(band n + 25) ≤ epoch n := by
  filter_upwards [epoch_high.eventually (tiny_epoch A),
    epoch_high.eventually (eventually_ge_atTop (room 0))] with n ht hn
  exact (Nat.mul_le_mul_left _ (by have := tier_log hn; unfold band; unfold epoch at *; omega :
    band n+25 ≤ epoch (epoch n)+1)).trans ht

lemma pitch_high : Tendsto pitch atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [power_eventually 2,epoch_high.eventually (eventually_ge_atTop (2*m))]
    with n hn he
  exact (Nat.lt_two_pow_self (n := m)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold power; omega))

lemma slot_high : Tendsto slot atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (wall m)] with n hn
  exact slot_ge hn

lemma edge_high : Tendsto edge atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [slot_high.eventually (eventually_ge_atTop (m+lag))] with n hn
  exact le_trans (by omega : m ≤ slot n-lag) (wall_id _)

end Erdos749.Narrows
