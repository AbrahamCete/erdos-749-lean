import Erdos749.CubeLayers

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {x : ℕ → ℕ} {a b n i j : ℕ}

/-!
A layer has multiplicative width less than two. Distinct layers are
separated by more than a dyadic shell. No lacunary growth is assumed
for individual primes; each prime has polynomial height in its index.
-/

def lo (x : ℕ → ℕ) (n : ℕ) := ∏ i ∈ range n, min (x (2*i)) (x (2*i+1))
def hi (x : ℕ → ℕ) (n : ℕ) := ∏ i ∈ range n, max (x (2*i)) (x (2*i+1))

lemma lo_step (x : ℕ → ℕ) (n : ℕ) :
    lo x (n+1) = lo x n * min (x (2*n)) (x (2*n+1)) := prod_range_succ _ _

lemma hi_step (x : ℕ → ℕ) (n : ℕ) :
    hi x (n+1) = hi x n * max (x (2*n)) (x (2*n+1)) := prod_range_succ _ _

lemma layer_bounds (ha : a ∈ layer x n) : lo x n ≤ a ∧ a ≤ hi x n := by
  induction n generalizing a with
  | zero =>
    simp [layer] at ha
    simp [lo,hi,ha]
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := in_next.mp ha
    obtain ⟨hl,hu⟩ := ih hb
    rw [lo_step,hi_step]
    rcases h with rfl|rfl
    · rw [mul_comm _ b]
      exact ⟨Nat.mul_le_mul hl (min_le_left _ _),Nat.mul_le_mul hu (le_max_left _ _)⟩
    · rw [mul_comm _ b]
      exact ⟨Nat.mul_le_mul hl (min_le_right _ _),Nat.mul_le_mul hu (le_max_right _ _)⟩

lemma layer_height (hx : Series x) (n : ℕ) : hi x n ≤ scale n ^ (64*n) := by
  have he (i) (hi : i ∈ range n) :
      max (x (2*i)) (x (2*i+1)) ≤ scale n ^ 64 := by
    have := mem_range.mp hi
    have hh (j) (hj : j/2 ≤ n) : x j ≤ scale n ^ 64 :=
      (hx.bound j).trans (Nat.pow_le_pow_left (by unfold scale; omega) _)
    exact max_le (hh _ (by omega)) (hh _ (by omega))
  exact (Finset.prod_le_prod he).trans_eq (by rw [prod_const,card_range,pow_mul])

lemma width (hx : Series x) (n : ℕ) : (n+2)*hi x n ≤ 2*(n+1)*lo x n := by
  induction n with
  | zero => simp [hi,lo]
  | succ n ih =>
    let m := min (x (2*n)) (x (2*n+1))
    let M := max (x (2*n)) (x (2*n+1))
    have hm : m ≤ M := (min_le_left _ _).trans (le_max_left _ _)
    have hu : M*(n+2)^2 ≤ m*((n+2)^2+1) := hx.near n
    have hh : (n+1)*(n+3)*M ≤ (n+2)^2*m := by nlinarith only [hm,hu]
    rw [hi_step,lo_step]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+2 by omega)
    change (n+2)*((n+1+2)*(hi x n * M)) ≤ (n+2)*(2*(n+1+1)*(lo x n * m))
    calc
      _ = ((n+2)*hi x n)*((n+3)*M) := by ring
      _ ≤ (2*(n+1)*lo x n)*((n+3)*M) := Nat.mul_le_mul_right _ ih
      _ = (2*lo x n)*((n+1)*(n+3)*M) := by ring
      _ ≤ (2*lo x n)*((n+2)^2*m) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring

lemma lo_mono (hx : Series x) : Monotone (lo x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [lo_step]
  exact Nat.le_mul_of_pos_right _ (lt_min (hx.prime _).pos (hx.prime _).pos)

lemma separated (hx : Series x) (hab : i < j) : 4*hi x i ≤ lo x j := by
  have hh : hi x i ≤ 2*lo x i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < i+2 by omega)
    exact (width hx i).trans (by nlinarith)
  refine LE.le.trans ?_ (lo_mono hx hab)
  rw [lo_step]
  have hp := le_min (hx.large (2*i)) (hx.large (2*i+1))
  exact (Nat.mul_le_mul_left 4 hh).trans (by nlinarith [Nat.mul_le_mul_left (lo x i) hp])

lemma same_layer (hx : Series x) (ha : a ∈ layer x i) (hb : b ∈ layer x j)
    (h₁ : a < 2*b) (h₂ : b < 2*a) : i = j := by
  obtain ⟨ha',ha''⟩ := layer_bounds ha
  obtain ⟨hb',hb''⟩ := layer_bounds hb
  rcases lt_trichotomy i j with h|h|h
  · have := separated hx h
    omega
  · exact h
  · have := separated hx h
    omega

end Erdos749.Cube
