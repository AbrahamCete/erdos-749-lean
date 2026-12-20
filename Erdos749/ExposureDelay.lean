import Erdos749.MarkedThreshold

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

variable {u : ℝ}

def delay (u : ℝ) (J : ℕ) : Coin where
  p i := if i < J then 0 else (profile u).p i
  pos i := by split <;> first | exact le_rfl | exact (profile u).pos _
  bound i := by split; norm_num; exact (profile u).bound _

lemma delay_zero (u : ℝ) (J : ℕ) : Tendsto (delay u J).p atTop (𝓝 0) := by
  refine (Marked.vanishes u).congr' ?_
  filter_upwards [eventually_ge_atTop J] with n hn
  simp [delay,not_lt.mpr hn]

lemma delay_cost (hu : 0 ≤ u) (J n : ℕ) :
    0 ≤ (profile u).total n - (delay u J).total n ∧
    (profile u).total n - (delay u J).total n ≤ J * (2*u*central (n/2)) := by
  have he (i) (hi : i ∈ slots n) : (profile u).prob n i - (delay u J).prob n i =
      if i < J then (profile u).prob n i else 0 := by
    have hh := (slot _ _).mp hi
    by_cases h : i < J
    · simp [delay,Coin.prob,h]
    · simp [delay,Coin.prob,h,show ¬n-i < J by omega]
  rw [Coin.total,Coin.total,← sum_sub_distrib,sum_congr rfl he,← sum_filter]
  have hc : ((slots n).filter (· < J)).card ≤ J :=
    (card_le_card (show (slots n).filter (· < J) ⊆ range J from fun _ hi =>
      mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range _)
  have hh := sum_le_card_nsmul ((slots n).filter (· < J)) ((profile u).prob n)
    (2*u*central (n/2)) (fun _ hi => profile_small hu _ _ (mem_filter.mp hi).1)
  rw [nsmul_eq_mul] at hh
  exact ⟨sum_nonneg fun _ _ => Coin.prob_pos _ _ _,hh.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (mul_nonneg (by positivity) (central_pos _).le))⟩

lemma delay_total (hu : 0 ≤ u) (J : ℕ) : Tendsto (delay u J).total atTop (𝓝 u) := by
  have hh := (central_half_zero.const_mul (2*u)).const_mul (J:ℝ)
  simp only [mul_zero] at hh
  have he := squeeze_zero (fun n => (delay_cost hu J n).1) (fun n => (delay_cost hu J n).2) hh
  have ht := (total_limit hu).sub he
  rw [sub_zero] at ht
  exact ht.congr (fun _ => sub_sub_cancel _ _)

end Erdos749.Moment.Exposure
