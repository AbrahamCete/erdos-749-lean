import Erdos749.SevenDebtCubic

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked Erdos749.Moment.PowerDebt
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.SevenDebt

/-! A scale-free pointwise tradeoff between miss probability and
the number of available positive-probability strict edges. -/

variable {a : Coin} {n N k : ℕ} {v : Weights} {Y D R : ℝ}

lemma width (h : Vertices a n N v) :
    PowerDebt.mass a (side a n) ^ 2 ≤ 4 * (live a n).card := by
  have he : PowerDebt.mass a (side a n) = ∑ i ∈ live a n, a.p (pick a n i) := by
    rw [PowerDebt.mass,side,sum_image (pick_inj _ _),live,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · nlinarith only [size_square a n i,show ¬ 0 < a.prob n i from by assumption,
        a.pos (pick a n i)]
  have hp : (∑ i ∈ live a n, a.p (pick a n i)^2) ≤ a.total n :=
    (sum_le_sum fun i _ => size_square a n i).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => a.prob_pos n i)
  rw [he,mul_comm 4]
  exact (Marked.cauchy _ _).trans (mul_le_mul_of_nonneg_left
    (hp.trans h.project.total.2) (by positivity))

lemma clip (hd : 0 < D) (hk : k ≤ 4) :
    middle k * (-Y) ≤ D * middle k + 6/D^5 * Y^6 := by
  obtain ⟨hl,hu⟩ := middle_range hk
  by_cases hh : -Y ≤ D
  · rw [mul_comm D]
    exact (mul_le_mul_of_nonneg_left hh hl).trans (le_add_of_nonneg_right (by positivity))
  have hy : 0 ≤ -Y := hd.le.trans (le_of_not_ge hh)
  have he : (-Y) ≤ Y^6 / D^5 := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (le_of_not_ge hh) 5) hy).trans ?_
    exact le_of_eq (by ring)
  refine (mul_le_mul hu he hy (by norm_num)).trans ?_
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact le_add_of_nonneg_left (mul_nonneg hd.le hl)

lemma Seven.tail (h : Seven a n N v) (hd : 0 < D) :
    avg N v (probe a n) ≤ D * avg N v (fun F => middle (count n F)) +
      6/D^5 * (2048*(1+PowerDebt.mass a (side a n))^3) := by
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (sixth h.toVertices (side_sub _ h.length)) (by positivity : 0 ≤ 6/D^5)))
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun F hF => ?_
  have hs := mem_powerset.mp hF
  by_cases hh : count n F ≤ 4
  · have hb := mul_le_mul_of_nonneg_left
      (clip (Y := drift a (side a n) F) hd hh) (h.pos _ hs)
    unfold probe
    linarith only [hb]
  have hx : 9 < sumRep (↑F : Set ℕ) n := by rw [ordered]; omega
  simp [h.cap _ hs hx]

lemma Seven.sparse (h : Seven a n N v) (hl : Small a n) (hr : 1 ≤ R)
    (hb : PowerDebt.mass a (side a n) ≤ R^5) : 1 ≤ 1600*R^3*project n N v ∅ := by
  have hp : 0 < R := by linarith
  have hh := h.toVertices.project.empty.1
  by_cases hu : project n N v ∅ ≤ 1/100
  · have hd : 0 < 16*R^3 := by positivity
    have hh' : 1 + PowerDebt.mass a (side a n) ≤ 2*R^5 := by
      linarith only [hb,one_le_pow₀ hr (n := 5)]
    have he : 6/(16*R^3)^5 * (2048*(1+PowerDebt.mass a (side a n))^3) ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (add_nonneg (by norm_num : (0:ℝ) ≤ 1) (mass_pos _ _)) hh' 3,
        pow_nonneg hp.le 15]
    linarith only [h.signal hl hu,h.tail hd,he,mul_le_mul_of_nonneg_left (h.cost hl) hd.le]
  linarith only [hu,mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n := 3)) hh]

theorem Seven.trade (h : Seven a n N v) (hl : Small a n) (hr : 1 ≤ R) :
    R^10 ≤ 1600*R^13*project n N v ∅ + 4*(live a n).card := by
  have hp : 0 < R := by linarith
  by_cases hb : PowerDebt.mass a (side a n) ≤ R^5
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (h.sparse hl hr hb) (pow_nonneg hp.le 10)]
  have := h.toVertices.project.empty.1
  refine le_add_of_nonneg_of_le (by positivity) ?_
  linarith only [pow_le_pow_left₀ (by positivity) (le_of_not_ge hb) 2,width h.toVertices]

end Erdos749.Moment.SevenDebt
