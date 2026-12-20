import Erdos749.SevenDebtLinear

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked Erdos749.Moment.PowerDebt
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.SevenDebt

/-! The nonnegative cubic vanishing at 0,1 and 4 has tiny mass,
but its correlation with a linear probe is bounded away from zero. -/

variable {a : Coin} {n N k : ℕ} {v : Weights}

def middle (k : ℕ) := 2*fall 2 k - fall 3 k

lemma middle_range (hk : k ≤ 4) : 0 ≤ middle k ∧ middle k ≤ 6 := by
  interval_cases k <;> norm_num [middle,fall,Nat.descFactorial]

lemma Seven.mean (h : Seven a n N v) {j : ℕ} (hj : j ≤ 3) :
    avg N v (fun F => fall j (count n F)) = Cubic.moment a j n := by
  have ht (F : Finset ℕ) (_ : F ∈ (range N).powerset) : hits n F ∈ (slots n).powerset :=
    mem_powerset.mpr (filter_subset _ _)
  rw [avg,← sum_fiberwise_of_maps_to ht,← h.toVertices.project.mean hj]
  refine sum_congr rfl fun S _ => ?_
  rw [project,Finset.sum_mul]
  exact sum_congr rfl fun F hF => by rw [count,(mem_filter.mp hF).2]

theorem Seven.cost (h : Seven a n N v) (hl : Small a n) :
    avg N v (fun F => middle (count n F)) ≤ 74 * project n N v ∅ := by
  have he : avg N v (fun F => middle (count n F)) =
      2 * Cubic.moment a 2 n - Cubic.moment a 3 n := by
    rw [← h.mean (by decide : 2 ≤ 3),← h.mean (by decide : 3 ≤ 3)]
    simp only [avg,middle,mul_sub,mul_left_comm (v _) 2,← Finset.mul_sum,sum_sub_distrib]
  rw [he,moment_two,moment_three]
  have hm := h.toVertices.project
  have hh : a.total n ^ 2 ≤ 16 := by
    exact (pow_le_pow_left₀ (total_pos _ _) hm.total.2 2).trans (by norm_num)
  have ht : 0 ≤ powers a 3 n := sum_nonneg fun _ _ => pow_nonneg (a.prob_pos _ _) _
  linarith only [mul_le_mul_of_nonneg_right (hm.tight hl.light) (sq_nonneg (a.total n)),
    mul_le_mul_of_nonneg_right hh hm.empty.1,
    mul_le_mul_of_nonneg_right hm.total.2 (squares_pos a n),
    h.squares hl,ht]

def probe (a : Coin) (n) (F : Finset ℕ) :=
  middle (count n F) * (-drift a (side a n) F)

theorem Seven.signal (h : Seven a n N v) (hl : Small a n)
    (hu : project n N v ∅ ≤ 1/100) : 3 ≤ avg N v (probe a n) := by
  have he : avg N v (probe a n) = avg N v (firstStat a n 3) -
      2 * avg N v (firstStat a n 2) := by
    unfold avg
    rw [Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun F _ => by simp only [probe,middle,firstStat]; ring
  have hm := h.toVertices.project
  have hv := (hm.light hl.light).1
  have ht : 0 ≤ powers a 3 n := sum_nonneg fun _ _ => pow_nonneg (a.prob_pos _ _) _
  have hx : 39/20 ≤ a.total n := by linarith only [hm.tight hl.light,hu]
  have hy : a.total n ≤ 201/100 := by linarith only [hm.upper,hv]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 39/20) hx 3
  have hh' := pow_le_pow_left₀ (total_pos a n) hy 2
  have h2 := (marked_firstStat h hl (by decide : 2 ≤ 3)).2
  have h3 := (marked_firstStat h hl (by decide : 3 ≤ 3)).1
  norm_num only [moment_two,moment_three,Nat.cast_ofNat] at h2 h3
  rw [he]
  linarith only [h2,h3,hh,hh',hv,ht,squares_pos a n,
    mul_le_mul_of_nonneg_right hy (squares_pos a n)]

end Erdos749.Moment.SevenDebt
