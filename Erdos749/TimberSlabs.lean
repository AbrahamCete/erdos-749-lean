import Erdos749.TimberPitch

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def wall : ℕ → ℕ
  | 0 => 0
  | i+1 => wall i + pitch (wall i)

@[simp] lemma wall_zero : wall 0 = 0 := rfl
lemma wall_succ (i : ℕ) : wall (i+1) = wall i + pitch (wall i) := rfl

lemma wall_mono : StrictMono wall := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact Nat.lt_add_of_pos_right (pitch_pos _)

lemma wall_id (i : ℕ) : i ≤ wall i := wall_mono.id_le i

lemma aligned_next (h : pitch x ∣ x) : x + pitch x ≤ 2^(epoch x+1) := by
  have he : pitch x ∣ 2^(epoch x+1) := pow_dvd_pow _ (by unfold power; omega)
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := he
  have hkm := Nat.lt_of_mul_lt_mul_left (hk.symm.trans_lt ((epoch_gt x).trans_eq hm))
  calc
    _ = pitch x * (k+1) := by rw [mul_add,mul_one,← hk]
    _ ≤ pitch x * m := Nat.mul_le_mul_left _ hkm
    _ = _ := hm.symm

lemma same_pitch (h : epoch n = epoch m) : pitch n = pitch m := by
  rw [pitch,pitch,power,power,band,band,h]

lemma align (i : ℕ) : pitch (wall i) ∣ wall i := by
  induction i with
  | zero => rw [wall_zero];exact dvd_zero _
  | succ i ih =>
    have hh : wall (i+1) ≤ 2^(epoch (wall i)+1) := aligned_next ih
    rcases hh.eq_or_lt with he|hl
    · have hq : epoch (wall (i+1)) = epoch (wall i)+1 := by
        rw [he,epoch,Nat.log_pow (by decide)]
      have hw := pitch_dvd_epoch (wall (i+1))
      rwa [hq,← he] at hw
    · have hq : epoch (wall (i+1)) = epoch (wall i) := by
        have hp : wall (i+1) ≠ 0 := (show 0 < wall (i+1) by have := wall_id (i+1); omega).ne'
        exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hp hl))
          (epoch_mono (wall_mono.monotone (Nat.le_succ i)))
      rw [same_pitch hq,wall_succ]
      exact dvd_add ih (dvd_refl _)

def slot (n : ℕ) := Nat.findGreatest (fun j => wall j ≤ n) n

lemma wall_le (n : ℕ) : wall (slot n) ≤ n :=
  Nat.findGreatest_spec (P := fun i => wall i ≤ n) (Nat.zero_le _) (by simp)

lemma slot_ge (h : wall i ≤ n) : i ≤ slot n :=
  Nat.le_findGreatest (P := fun j => wall j ≤ n) ((wall_id _).trans h) h

lemma wall_gt (n : ℕ) : n < wall (slot n + 1) :=
  lt_of_not_ge (fun h => (Nat.not_succ_le_self _) (slot_ge h))

lemma slot_mono : Monotone slot := fun _ _ h => slot_ge ((wall_le _).trans h)

@[simp] lemma slot_wall (i : ℕ) : slot (wall i) = i :=
  le_antisymm (wall_mono.le_iff_le.mp (wall_le _)) (slot_ge le_rfl)

lemma epoch_slot (n : ℕ) : epoch (wall (slot n)) = epoch n := by
  by_cases hn : n = 0
  · have hh := Nat.eq_zero_of_le_zero ((wall_le n).trans hn.le)
    rw [hh,hn]
  have hl := (wall_gt n).trans_le (aligned_next (align _))
  exact le_antisymm (epoch_mono (wall_le n))
    (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hn hl))

lemma pitch_slot (n : ℕ) : pitch (wall (slot n)) = pitch n :=
  same_pitch (epoch_slot n)

lemma border (n : ℕ) : n < wall (slot n) + pitch n := by
  simpa only [wall_succ,pitch_slot] using wall_gt n

end Erdos749.Timber
