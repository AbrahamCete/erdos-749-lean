import Erdos749.TideWave

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
def signal (A : Set ℕ) (D N : ℕ) : ℝ :=
  ∑ k ∈ belt (2*N+1) D, ‖wave A (N:=N) k‖ ^ 4

def energy (A : Set ℕ) (N : ℕ) : ℝ :=
  ∑ k : Loop N, ‖wave A k‖ ^ 4

def swing (A : Set ℕ) (N M L : ℕ) : ℝ :=
  ∑ x, ‖blur M (pulse A N) x - blur L (pulse A N) x‖^2

lemma signal_pos (A : Set ℕ) (D N : ℕ) : 0 ≤ signal A D N := by
  unfold signal
  positivity

theorem bandpass (A : Set ℕ) (hj : 0 < j) (hd : 0 < D) (hl : 2*D*j ≤ L)
    (hm : L ≤ M) (hu : 8*D*j*M ≤ 2*N+1) :
    (2*(N : ℝ)+1) * swing A N M L ≤
      4 * signal A D N + (2/(j : ℝ))^2 * energy A N := by
  have hx : 0 < L := (by positivity : 0 < 2*D*j).trans_le hl
  have hy : 0 < M := hx.trans_le hm
  have h := difference (pulse A N) M L
  push_cast at h
  unfold swing signal energy
  rw [h, belt, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [square, norm_pow, ← pow_mul, show 2*2 = 4 from rfl]
  split
  · have hh : ‖kernel M k - kernel L k‖^2 ≤ 4 := by
      have hb := (norm_sub_le _ _).trans (add_le_add (lens k hy) (lens k hx))
      nlinarith [norm_nonneg (kernel M k - kernel L k)]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rename_i hn
    rw [mul_zero, zero_add]
    have hk : k ∉ belt (2*N+1) D := by simpa [belt] using hn
    gcongr
    exact outside hk hj hd hl hm hu

theorem estimate (h : ∀ t, sumRep A t ≤ C)
    (hj : 0 < j) (hd : 0 < D) (hl : 2*D*j ≤ L)
    (hm : L ≤ M) (hu : 8*D*j*M ≤ 2*N+1) (hn : 0 < N) :
    (N : ℝ) * swing A N M L ≤
      4 * signal A D N + (6*(C : ℝ)/j)^2 * N^2 := by
  have hb : (2*(N : ℝ)+1) ≤ 3 * N := by
    have := (show (1 : ℝ) ≤ N by exact_mod_cast hn)
    linarith
  calc
    _ ≤ (2*(N : ℝ)+1) * swing A N M L := by
      unfold swing
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
    _ ≤ _ := bandpass A hj hd hl hm hu
    _ ≤ 4 * signal A D N + (2/(j : ℝ))^2 * ((3*(N : ℝ))^2 * C^2) := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left ((total h N).trans (by gcongr)) (sq_nonneg _)
    _ = _ := by ring

end Erdos749.Tide
