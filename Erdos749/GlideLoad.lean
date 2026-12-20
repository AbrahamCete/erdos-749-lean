import Erdos749.GlideTempo

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

/-- Route exactly one raw digit at each time. The second clock absorbs
the fractional remainder of the first clock, not a second rounding loss. -/
def load (i : Bool) (k : ℕ) : ℕ :=
  if i then ⌊depth true k⌋₊ else k - ⌊depth true k⌋₊

lemma floor_le (k : ℕ) : ⌊depth true k⌋₊ ≤ k := by
  exact_mod_cast (Nat.floor_le (depth_nonneg true k)).trans (depth_le true k)

lemma load_sum (k : ℕ) : load true k + load false k = k := by
  simp [load, Nat.add_sub_of_le (floor_le k)]

lemma approx (i : Bool) (k : ℕ) :
    depth i k ≤ (load i k:ℝ) + 1 ∧ (load i k:ℝ) ≤ depth i k + 1 := by
  have a := Nat.floor_le (depth_nonneg true k)
  have b := Nat.lt_floor_add_one (depth true k)
  cases i
  · have f : (load true k:ℝ) + load false k = k := by exact_mod_cast load_sum k
    change (↑⌊depth true k⌋₊:ℝ) + _ = _ at f
    constructor <;> linarith [depth_sum k]
  · change depth true k ≤ (↑⌊depth true k⌋₊:ℝ) + 1 ∧ (↑⌊depth true k⌋₊:ℝ) ≤ _
    exact ⟨b.le, by linarith⟩

lemma load_le (i : Bool) (k : ℕ) : load i k ≤ k := by
  cases i <;> have := load_sum k <;> omega

lemma left_step (k : ℕ) : load true k ≤ load true (k+1) ∧
    load true (k+1) ≤ load true k + 1 := by
  refine ⟨Nat.floor_mono (step true k), ?_⟩
  have h := depth_sum (k+1)
  push_cast at h
  have a : (↑⌊depth true (k+1)⌋₊:ℝ) < ↑⌊depth true k⌋₊ + 2 := by
    linarith [Nat.floor_le (depth_nonneg true (k+1)), Nat.lt_floor_add_one (depth true k),
      depth_sum k, step false k]
  have z : ⌊depth true (k+1)⌋₊ < ⌊depth true k⌋₊ + 2 := by exact_mod_cast a
  change ⌊depth true (k+1)⌋₊ ≤ ⌊depth true k⌋₊ + 1
  omega

def lamp (k : ℕ) : Bool := decide (load true k < load true (k+1))

lemma load_step (k : ℕ) (i : Bool) :
    load i (k+1) = load i k + if lamp k = i then 1 else 0 := by
  have a := left_step k
  have b := load_sum k
  have d := load_sum (k+1)
  cases i <;> simp only [lamp, decide_eq_true_eq, decide_eq_false_iff_not] <;> split <;> omega

lemma at_row {i : Bool} {k d : ℕ} (h : d < load i k) :
    ∃ t < k, lamp t = i ∧ load i t = d := by
  induction k with
  | zero => have := load_le i 0; omega
  | succ k ih =>
    by_cases hd : d < load i k
    · obtain ⟨t,a,b,f⟩ := ih hd
      exact ⟨t, by omega, b, f⟩
    rw [load_step] at h
    split at h
    · exact ⟨k, by omega, by assumption, by omega⟩
    · omega

end Erdos749.Glide
