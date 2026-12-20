import Erdos749.PowerDebtProbe

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.PowerDebt

/-! The sign of (X−1)(X−4) detects an empty strict fibre. A
nonnegative quadratic multiplier and an independent sixth-moment
bound turn this into a price at every individual target. -/

variable {a : Coin} {n N k : ℕ} {v : Weights}

def price (a : Coin) (n : ℕ) (F : Finset ℕ) :=
  (fall 2 (count n F) - 4*fall 1 (count n F) + 4) * drift a (side a n) F ^ 2

lemma expand (h : Vertices a n N v) :
    avg N v (price a n) = avg N v (stat a n 2) - 4*avg N v (stat a n 1) +
       4*energy a (side a n) := by
  rw [← variance h (side_sub _ h.length)]
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun F _ => by simp only [price,stat]; ring

lemma lower (h : Vertices a n N v) (hl : Small a n)
    (hu : project n N v ∅ ≤ 1/100) :
    4 - 24 * project n N v ∅ * mass a (side a n) ≤ avg N v (price a n) := by
  have hm := h.project
  have hx : 19/10 ≤ a.total n := by linarith only [hm.tight hl.light,hu]
  have hv := (hm.light hl.light).1
  have hy : a.total n ≤ 21/10 := by linarith only [hm.upper,hv]
  have h1 := (marked_stat h hl (by decide : 1 ≤ 2)).2
  have h2 := (marked_stat h hl (by decide : 2 ≤ 2)).1
  norm_num only [moment_one,moment_two,Nat.cast_ofNat,Nat.cast_one,one_pow] at h1 h2
  have hd := debt hm hl (by linarith)
  have he := (energy_le a (side a n))
  have hs : (19/10:ℝ)^2 ≤ a.total n ^ 2 := pow_le_pow_left₀ (by norm_num) hx _
  rw [expand h]
  linarith only [h1,h2,hs,hy,hv,hd,
    mul_le_mul_of_nonneg_right he.2 (squares_pos a n),
    mul_nonneg he.1 (sq_nonneg (a.total n-2))]

lemma upper_one {Y D : ℝ} (hd : 0 < D) (hk : k ≤ 4) :
    (fall 2 k - 4*fall 1 k + 4) * Y^2 ≤
      (if k = 0 then 4*D else 0) + 4/D^2*Y^6 := by
  have hn : 0 ≤ 4/D^2*Y^6 := by positivity
  by_cases hz : k = 0
  · have hy : Y^2 ≤ D + Y^6/D^2 := by
      by_cases he : Y^2 ≤ D
      · exact he.trans (le_add_of_nonneg_right (by positivity))
      have h' : Y^2 ≤ Y^6/D^2 := (le_div_iff₀ (by positivity : 0 < D^2)).mpr
        (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (le_of_not_ge he) 2) (sq_nonneg Y)])
      exact h'.trans (le_add_of_nonneg_left hd.le)
    rw [hz,ite_eq_left rfl,div_mul_eq_mul_div,mul_div_assoc]
    norm_num [fall,Nat.descFactorial]
    linarith only [hy]
  have hb : fall 2 k - 4*fall 1 k + 4 ≤ 0 := by
    interval_cases k <;> norm_num [fall,Nat.descFactorial] at *
  rw [ite_eq_right hz,zero_add]
  exact (mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg Y)).trans hn

lemma upper (h : Vertices a n N v) {D : ℝ} (hd : 0 < D) :
    avg N v (price a n) ≤ 4 * D * project n N v ∅ +
      4/D^2 * (2048 * (1+mass a (side a n))^3) := by
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (sixth h (side_sub _ h.length)) (by positivity : 0 ≤ 4/D^2)))
  unfold avg project
  rw [sum_filter,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun F hF => ?_
  have hs := mem_powerset.mp hF
  by_cases hh : count n F ≤ 4
  · have hb := mul_le_mul_of_nonneg_left
      (upper_one (Y := drift a (side a n) F) hd hh) (h.pos _ hs)
    simp only [price]
    unfold count at *
    simp only [card_eq_zero,mul_ite,mul_zero,mul_add] at hb ⊢
    split_ifs at * <;> linarith only [hb]
  have hx : 9 < sumRep (↑F : Set ℕ) n := by rw [ordered]; omega
  simp [h.cap _ hs hx]

theorem local_price (h : Vertices a n N v) (hl : Small a n) :
    1 ≤ 256 * √((1+mass a (side a n))^3) * project n N v ∅ := by
  let B := mass a (side a n)
  let D := √((1+B)^3)
  have hb : 0 ≤ B := mass_pos _ _
  have he : D^2 = (1+B)^3 := sq_sqrt (by positivity)
  have hp : 0 < D := by unfold D; positivity
  have hd : 1+B ≤ D := by
    apply le_of_sq_le_sq _ hp.le
    rw [he]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  change 1 ≤ 256 * D * _
  have hs := h.project.empty.1
  by_cases hz : project n N v ∅ ≤ 1/100
  · have hu := upper h (D := 128*D) (by positivity)
    have hl' := lower h hl hz
    have hc : 4/(128*D)^2 * (2048*(1+B)^3) = 1/2 := by
      rw [← he]
      field_simp
      ring
    change avg N v (price a n) ≤ _ + 4/(128*D)^2 * (2048*(1+B)^3) at hu
    change 4 - 24 * project n N v ∅ * B ≤ _ at hl'
    linarith only [hu,hl',hc,mul_le_mul_of_nonneg_right hd hs,hs]
  linarith only [hz,mul_le_mul_of_nonneg_right hd hs,mul_nonneg hb hs]

end Erdos749.Moment.PowerDebt
