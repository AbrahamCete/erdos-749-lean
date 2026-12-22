import Erdos749.NarrowsBatch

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

def grain (n i : ℕ) :=
  if i < frontier n then newPitch n else max (basePitch n) (pitch i)

def Aligned (n i : ℕ) := grain n i ∣ i

lemma grain_new (h : i < frontier n) : grain n i = newPitch n := ite_eq_left h
lemma grain_old (h : frontier n ≤ i) :
    grain n i = max (basePitch n) (pitch i) := ite_eq_right h.not_gt

lemma base_dvd (n : ℕ) : basePitch n ∣ newPitch n := pitch_dvd (prior_le n)

lemma grain_base (n i : ℕ) : basePitch n ∣ grain n i := by
  unfold grain
  split
  · exact base_dvd n
  rcases le_total (prior n) i with h|h
  · rw [basePitch,max_eq_right (pitch_mono h)]
    exact pitch_dvd h
  rw [basePitch,max_eq_left (pitch_mono h)]

lemma grain_pos (n i : ℕ) : 0 < grain n i := by
  unfold grain
  split
  · exact pitch_pos _
  exact lt_of_lt_of_le (pitch_pos _) (le_max_left ..)

lemma grain_lb (n i : ℕ) : basePitch n ≤ grain n i :=
  Nat.le_of_dvd (grain_pos ..) (grain_base ..)

lemma grid_front (hi : i ≤ cove n) : grain n i ∣ newPitch n := by
  unfold grain
  split
  · exact dvd_rfl
  rcases max_choice (basePitch n) (pitch i) with h|h
  · rw [h];exact base_dvd n
  rw [h];exact pitch_dvd hi

lemma grain_dvd (hn : Mature n) (hi : i ≤ n) : grain n i ∣ pitch n := by
  rcases le_total i (cove n) with h|h
  · exact (grid_front h).trans (pitch_dvd hn.cove_le)
  rw [grain_old (hn.frontier_end.trans h),basePitch,max_eq_right (pitch_mono ((prior_le n).trans h))]
  exact pitch_dvd hi

lemma grain_le (hn : Mature n) (hi : i ≤ n) : grain n i ≤ pitch n :=
  Nat.le_of_dvd (pitch_pos n) (grain_dvd hn hi)

lemma immutable (hn : Mature n) (hi : cove n ≤ i) : grain n i = pitch i := by
  rw [grain_old (hn.frontier_end.trans hi),
    basePitch,max_eq_right (pitch_mono ((prior_le n).trans hi))]

lemma ground_dvd (hn : Mature n) (i : ℕ) : pitch i ∣ grain n i := by
  unfold grain
  split
  · rename_i h
    exact pitch_dvd (h.le.trans hn.frontier_end)
  rcases le_total i (prior n) with h|h
  · rw [basePitch,max_eq_left (pitch_mono h)];exact pitch_dvd h
  rw [basePitch,max_eq_right (pitch_mono h)]

lemma power_edge (h : Edge i) : pitch i ∣ i := by
  simpa only [show wall (slot i) = i from h] using align (slot i)

lemma ground_end (h : pitch i ∣ i) : pitch (i+pitch i) ∣ i+pitch i := by
  rcases (aligned_next h).eq_or_lt with he|he
  · rw [he]; exact power_edge (Edge.of_pow _)
  have he' : epoch (i+pitch i) = epoch i :=
    le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow
      (ne_of_gt (Nat.add_pos_right i (pitch_pos i))) he)) (epoch_mono (Nat.le_add_right ..))
  rw [same_pitch he']
  exact dvd_add h dvd_rfl

lemma grid_stop (hn : Mature n) (hi : Aligned n i) (hj : Aligned n j) (h : i < j) :
    i+grain n i ≤ j := by
  rcases lt_or_ge i (frontier n) with hu|hu
  · have hp : newPitch n ∣ i := by simpa [Aligned,grain_new hu] using hi
    rw [grain_new hu]
    rcases lt_or_ge j (frontier n) with hv|hv
    · exact divisor hp (by simpa [Aligned,grain_new hv] using hj) h
    have hg : newPitch n ∣ frontier n := (pitch_dvd hn.cove_le).trans (pitch_frontier n)
    exact (divisor hp hg hu).trans hv
  apply divisor hi _ h
  rw [grain_old hu]
  rcases max_choice (basePitch n) (pitch i) with ht|ht
  · rw [ht]; exact (grain_base ..).trans hj
  rw [ht]; exact (pitch_dvd h.le).trans ((ground_dvd hn _).trans hj)

lemma grid_next (hn : Mature n) (hi : Aligned n i) : Aligned n (i+grain n i) := by
  have hh : grain n i ∣ i+grain n i := dvd_add hi dvd_rfl
  rcases lt_or_ge i (frontier n) with h|h
  · have hs : Aligned n (frontier n) :=
      (grain_dvd hn (hn.frontier_end.trans hn.cove_le)).trans (pitch_frontier n)
    apply (grid_front ((grid_stop hn hi hs h).trans hn.frontier_end)).trans
    exact (grain_new h ▸ hh : newPitch n ∣ i+grain n i)
  rw [Aligned,grain_old (h.trans (Nat.le_add_right ..))]
  rcases max_choice (basePitch n) (pitch (i+grain n i)) with he|he
  · rw [he]; exact (grain_base ..).trans hh
  rw [he]
  rcases le_total (prior n) i with he|he
  · have hh' : grain n i = pitch i := by rw [grain_old h,basePitch,max_eq_right (pitch_mono he)]
    rw [hh']
    exact ground_end ((ground_dvd hn _).trans hi)
  have hh' : grain n i = basePitch n := by rw [grain_old h,basePitch,max_eq_left (pitch_mono he)]
  rcases he.eq_or_lt with he|he
  · rw [hh',he];exact ground_end (power_edge (Edge.of_pow _))
  have hs : basePitch n ∣ prior n := power_edge (Edge.of_pow _)
  have hu := divisor ((grain_base ..).trans hi) hs he
  rw [hh'] at hh ⊢
  exact (pitch_dvd hu).trans hh

end Erdos749.Narrows
