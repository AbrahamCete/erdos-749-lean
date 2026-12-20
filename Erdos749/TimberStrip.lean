import Erdos749.TimberEdge

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

private theorem lag_exists : ∃ t : ℕ, t = 2^24 := ⟨_,rfl⟩

-- Keep the predecessor recursion for subtraction from unfolding 2^24 steps.
def lag : ℕ := lag_exists.choose
lemma lag_eq : lag = 2^24 := lag_exists.choose_spec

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

end Erdos749.Timber
