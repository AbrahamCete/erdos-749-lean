import Erdos749.MarkedLaw

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! The two facets of the scalar count body and the extra constraint
visible after conditioning on two marked hits. -/

variable {a : Coin} {n i j : ℕ} {w : Weights}

lemma total_pos (a : Coin) (n) : 0 ≤ a.total n :=
  sum_nonneg fun _ _ => a.prob_pos _ _

lemma Law.total (h : Law a 4 n w) : 1 - w ∅ ≤ a.total n ∧ a.total n ≤ 4 := by
  rw [← moment_one,← h.mean (by decide : 1 ≤ 3)]
  constructor
  · rw [← h.norm,← atom n w,← sum_sub_distrib]
    refine sum_le_sum fun S hS => ?_
    have hp := h.pos S (mem_powerset.mp hS)
    by_cases hz : S.card = 0
    · simp [fall,hz]
    · simp only [ite_eq_right hz,mul_zero,sub_zero]
      exact le_mul_of_one_le_right hp (by simpa [fall] using Nat.one_le_iff_ne_zero.mpr hz)
  · calc
      _ ≤ ∑ S ∈ (slots n).powerset, w S * 4 := by
        refine sum_le_sum fun S hS => ?_
        have hs := mem_powerset.mp hS
        by_cases hh : 4 < S.card
        · simp [h.cap _ hs hh]
        exact mul_le_mul_of_nonneg_left (by simpa [fall] using Nat.le_of_not_gt hh)
          (h.pos _ hs)
      _ = 4 := by rw [← Finset.sum_mul,h.norm,one_mul]

lemma Law.lower (h : Law a 4 n w) :
    let x := a.total n - 2
    powers a 2 n ≤ x*(4+x+x^2-3*powers a 2 n)+2*powers a 3 n+12*w ∅ := by
  have hp (S) (hs : S ∈ (slots n).powerset) :
      0 ≤ w S * (fall 3 S.card - 5*fall 2 S.card + 12*fall 1 S.card -
        12*fall 0 S.card + 12*(if S.card = 0 then 1 else 0)) := by
    have hu := mem_powerset.mp hs
    by_cases hh : 4 < S.card
    · simp [h.cap _ hu hh]
    apply mul_nonneg (h.pos _ hu)
    have he := Nat.le_of_not_gt hh
    generalize S.card = k at he ⊢
    interval_cases k <;> norm_num [fall,Nat.descFactorial]
  have hs := sum_nonneg hp
  simp only [mul_add,mul_sub,mul_left_comm (w _) 5,mul_left_comm (w _) 12,
    sum_sub_distrib,sum_add_distrib,← mul_sum,h.mean le_rfl,h.mean (by decide : 2 ≤ 3),
    h.mean (by decide : 1 ≤ 3),h.mean (by decide : 0 ≤ 3),atom,moment_three,moment_two,
    moment_one,moment_zero] at hs
  dsimp
  linarith only [hs]

lemma Law.upper (h : Law a 4 n w) : a.total n - 2 ≤ powers a 2 n := by
  have hp (S) (hs : S ∈ (slots n).powerset) :
      w S * (fall 3 S.card - 4*fall 2 S.card + 8*fall 1 S.card - 8*fall 0 S.card) ≤ 0 := by
    have hu := mem_powerset.mp hs
    by_cases hh : 4 < S.card
    · simp [h.cap _ hu hh]
    apply mul_nonpos_of_nonneg_of_nonpos (h.pos _ hu)
    have he := Nat.le_of_not_gt hh
    generalize S.card = k at he ⊢
    interval_cases k <;> norm_num [fall,Nat.descFactorial]
  have hs := sum_nonpos hp
  simp only [mul_add,mul_sub,mul_left_comm (w _) 4,mul_left_comm (w _) 8,
    sum_sub_distrib,sum_add_distrib,← mul_sum,h.mean le_rfl,h.mean (by decide : 2 ≤ 3),
    h.mean (by decide : 1 ≤ 3),h.mean (by decide : 0 ≤ 3),moment_three,moment_two,
    moment_one,moment_zero] at hs
  have ht : 0 ≤ powers a 3 n := sum_nonneg fun _ _ => pow_nonneg (a.prob_pos _ _) _
  have hv : 0 ≤ powers a 2 n := sum_nonneg fun _ _ => sq_nonneg _
  let x := a.total n - 2
  have h1 : 0 < x^2 + 2*x + 4 := by nlinarith only [sq_nonneg (x+1)]
  have h2 : 0 ≤ powers a 2 n * (x^2-x+2) :=
    mul_nonneg hv (by nlinarith only [sq_nonneg (2*x-1)])
  apply le_of_mul_le_mul_right _ h1
  unfold x at *
  linarith only [hs,ht,h2]

def Light (a : Coin) (n : ℕ) := ∀ i ∈ slots n, a.prob n i ≤ 1/1000

lemma squares_pos (a : Coin) (n) : 0 ≤ powers a 2 n :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma Law.light (h : Law a 4 n w) (hl : Light a n) :
    powers a 2 n ≤ 1/250 ∧ powers a 3 n ≤ powers a 2 n / 1000 := by
  constructor
  · have hh : powers a 2 n ≤ (1/1000) * a.total n := by
      rw [Coin.total,Finset.mul_sum]
      exact sum_le_sum fun i hi => by rw [sq]; gcongr; exacts [a.prob_pos n i,hl i hi]
    linarith only [hh,h.total.2]
  · rw [powers,powers,Finset.sum_div]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_right (hl i hi) (sq_nonneg (a.prob n i))]

lemma Law.factor (h : Law a 4 n w) (hl : Light a n) :
    let x := a.total n - 2
    let y := 4 + x + x^2 - 3*powers a 2 n
    3 ≤ y ∧ y ≤ 10 ∧ powers a 2 n/2 ≤ x*y+12*w ∅ := by
  obtain ⟨hl1,hl2⟩ := h.light hl
  have hh := h.lower
  dsimp at hh ⊢
  have ht := h.total.2
  have hn := total_pos a n
  have hv := squares_pos a n
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hl1,sq_nonneg (2*a.total n-3)]
  · nlinarith only [ht,hv,mul_le_mul_of_nonneg_left ht hn]
  · linarith only [hh,hl2,hv]

lemma Law.tight (h : Law a 4 n w) (hl : Light a n) :
    -4*w ∅ ≤ a.total n - 2 := by
  obtain ⟨h1,_,h3⟩ := h.factor hl
  by_cases hx : 0 ≤ a.total n - 2
  · linarith only [hx,h.empty.1]
  · linarith only [mul_le_mul_of_nonpos_left h1 (le_of_not_ge hx),h3,squares_pos a n]

lemma Law.sparse (h : Law a 4 n w) (hl : Light a n)
    (hi : i ∈ slots n) (hj : j ∈ slots n) (hne : i ≠ j)
    (hpi : 0 < a.prob n i) (hpj : 0 < a.prob n j) :
    powers a 2 n ≤ 20 * (a.prob n i + a.prob n j) + 24*w ∅ := by
  obtain ⟨h1,h2,h3⟩ := h.factor hl
  have hx := marked_bound h hi hj hne hpi hpj
  linarith only [h3,mul_le_mul_of_nonneg_right hx ((by norm_num : (0:ℝ) ≤ 3).trans h1),
    mul_le_mul_of_nonneg_left h2 (add_pos hpi hpj).le]

lemma split_sum (a : Coin) (n) :
    (a.p ⋆₀ a.p) n = 2*a.total n + (midProb a n)^2 := by
  rw [via_range]
  change ∑ i ∈ range (n+1), a.prob n i = _
  rw [halve n (a.prob n) (fun i hi => by
    simp [Coin.prob,Nat.sub_sub_self hi,mul_comm])]
  congr 1
  unfold center midProb Coin.prob
  split_ifs with h
  · rw [show n-n/2 = n/2 by omega,sq]
  · ring

lemma mid_range (a : Coin) (n) : 0 ≤ midProb a n ∧ midProb a n ≤ 1 := by
  unfold midProb
  split
  · exact ⟨a.pos _,a.bound _⟩
  · norm_num

def Fits (a : Coin) (H : Seq) (n : ℕ) :=
  Light a n ∧ ∃ w, Law a 4 n w ∧ w ∅ ≤ H n + midProb a n

lemma Fits.error {H : Seq} (h : Fits a H n) (hn : 0 ≤ H n) :
    ((a.p ⋆₀ a.p) n - 4)^2 ≤ powers a 2 n/16 + 260*(H n + (midProb a n)^2) := by
  obtain ⟨hl,w,hw,hh⟩ := h
  obtain ⟨hm,hM⟩ := mid_range a n
  have hd : (midProb a n)^2 ≤ 1 := by nlinarith only [hm,hM]
  have hw2 : w ∅ ^2 ≤ 2*(H n + (midProb a n)^2) := by
    by_cases h : H n ≤ 1
    · nlinarith only [pow_le_pow_left₀ hw.empty.1 hh 2,
        sq_nonneg (H n - midProb a n),mul_le_mul_of_nonneg_left h hn]
    · nlinarith only [pow_le_pow_left₀ hw.empty.1 hw.empty.2 2,h,sq_nonneg (midProb a n)]
  have he : (a.total n - 2)^2 ≤ 16*w ∅ ^2 + powers a 2 n/250 := by
    by_cases hx : 0 ≤ a.total n - 2
    · linarith only [pow_le_pow_left₀ hx hw.upper 2,sq_nonneg (w ∅),
        mul_le_mul_of_nonneg_left (hw.light hl).1 (squares_pos a n)]
    · have ht : -(a.total n - 2) ≤ 4*w ∅ := by linarith only [hw.tight hl]
      linarith only [pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hx)) ht 2,squares_pos a n]
  rw [split_sum]
  linarith only [he,hw2,hn,squares_pos a n,sq_nonneg (midProb a n),
    mul_le_mul_of_nonneg_left hd (sq_nonneg (midProb a n)),
    sq_nonneg (2*(a.total n-2)-(midProb a n)^2)]

end Erdos749.Moment.Marked
