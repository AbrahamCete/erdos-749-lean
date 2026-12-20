import Erdos749.PowerDebtNoise

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.PowerDebt

/-! Observe just the rarer endpoint of each strict pair. This works
even if the profile is sparse inside the horizon. -/

variable {a : Coin} {n N i : ℕ} {S : Finset ℕ} {w : Weights}

def pick (a : Coin) (n i : ℕ) := if a.p i ≤ a.p (n-i) then i else n-i

def side (a : Coin) (n : ℕ) := (slots n).image (pick a n)

def Small (a : Coin) (n : ℕ) := ∀ i ∈ slots n, a.prob n i ≤ 1/1000000

lemma Small.light (h : Small a n) : Light a n := fun i hi => (h i hi).trans (by norm_num)

lemma pick_inj (a : Coin) (n : ℕ) : Set.InjOn (pick a n) (↑(slots n) : Set ℕ) := by
  intro i hi j hj
  have := (slot n i).mp hi
  have := (slot n j).mp hj
  unfold pick
  split_ifs <;> omega

lemma side_sub (a : Coin) (hn : n < N) : side a n ⊆ range N := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := (slot _ _).mp hj
  rw [mem_range,pick]
  split <;> omega

lemma paired (a : Coin) (h : S ⊆ slots n) : side a n ∩ ends n S = S.image (pick a n) := by
  ext i
  simp only [side,ends,mem_inter,mem_union,mem_image]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,hj'⟩
    refine ⟨j,?_,rfl⟩
    have := (slot n j).mp hj
    rcases hj' with hj'|⟨k,hk,hk'⟩
    · have := (slot n _).mp (h hj')
      rw [pick] at hj' this
      split at hj' <;> grind
    · have := (slot n k).mp (h hk)
      rw [pick] at hk'
      have : k = j := by split at hk' <;> omega
      exact this ▸ hk
  · rintro ⟨j,hj,rfl⟩
    refine ⟨⟨j,h hj,rfl⟩,?_⟩
    unfold pick
    split
    · exact .inl hj
    · exact .inr ⟨j,hj,rfl⟩

lemma size_square (a : Coin) (n i) : a.p (pick a n i)^2 ≤ a.prob n i := by
  rw [sq,Coin.prob,pick]
  split
  · next h => exact mul_le_mul_of_nonneg_left h (a.pos _)
  · next h => exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (a.pos _)

lemma Small.picked (h : Small a n) (hi : i ∈ slots n) : a.p (pick a n i) ≤ 1/1000 :=
  le_of_sq_le_sq ((size_square a n i).trans ((h _ hi).trans (by norm_num))) (by norm_num)

lemma Small.selected (h : Small a n) (hi : i ∈ side a n) : a.p i ≤ 1/1000 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h.picked hj

lemma small_late (ha : Tendsto a.p atTop (𝓝 0)) : ∀ᶠ n in atTop, Small a n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 1 / 1000000)))
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  intro i hi
  have := (slot n i).mp hi
  exact (mul_le_of_le_one_left (a.pos _) (a.bound i)).trans (hk (n-i) (by omega)).le

lemma count_sq (h : Marked.Law a 4 n w) : mass a (side a n) ^ 2 ≤ 4 * (n:ℝ) := by
  rw [mass,side,sum_image (pick_inj _ _)]
  refine (Marked.cauchy _ _).trans ?_
  have hcard : ((slots n).card:ℝ) ≤ n := by
    simp only [slots,card_range]
    exact_mod_cast show (n+1)/2 ≤ n by omega
  have hp : (∑ i ∈ slots n, a.p (pick a n i)^2) ≤ a.total n :=
    sum_le_sum fun i _ => size_square _ _ _
  rw [mul_comm 4]
  gcongr
  exact hp.trans h.total.2

lemma debt (h : Marked.Law a 4 n w) (hl : Small a n) (ha : 0 < a.total n) :
    powers a 2 n * mass a (side a n) ≤ 1/5 + 24*w ∅ * mass a (side a n) := by
  have hx : ((slots n).filter fun i => 0 < a.prob n i).Nonempty := by
    by_contra hn
    apply not_le_of_gt ha
    exact sum_nonpos fun i hi => le_of_not_gt fun hp =>
      hn ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩
  obtain ⟨j,hj,hj'⟩ := exists_min_image _ (a.prob n) hx
  obtain ⟨hj,hp⟩ := mem_filter.mp hj
  let V := powers a 2 n
  have he (i) (hi : i ∈ slots n) :
      V * a.p (pick a n i) ≤ 1/25 * a.prob n i + 24*w ∅ * a.p (pick a n i) +
        (if i = j then V else 0) := by
    have ht := hl.picked hi
    have hn := a.pos (pick a n i)
    have hw := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 24 by norm_num) h.empty.1) hn
    split
    · exact le_add_of_nonneg_of_le (add_nonneg
        (mul_nonneg (by norm_num) (a.prob_pos _ _)) hw)
        (mul_le_of_le_one_right (squares_pos _ _) (a.bound _))
    next hne =>
      rcases (a.prob_pos n i).eq_or_lt with hz|hh
      · have : a.p (pick a n i) = 0 := by nlinarith only [size_square a n i,hz]
        rw [this,← hz]
        simp
      have hb := h.sparse hl.light hi hj hne hh hp
      have hc : V ≤ 40*a.prob n i + 24*w ∅ := by
        unfold V
        linarith only [hb,hj' _ (mem_filter.mpr ⟨hi,hh⟩)]
      linarith only [mul_le_mul_of_nonneg_right hc hn,mul_le_mul_of_nonneg_left ht hh.le]
  have hs := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,sum_ite_eq',ite_eq_left hj] at hs
  rw [mass,side,sum_image (pick_inj _ _)]
  change V * _ ≤ _
  have hv : V ≤ 1/250 := (h.light hl.light).1
  have ht := h.total.2
  unfold Coin.total at ht
  linarith only [hs,hv,ht]

end Erdos749.Moment.PowerDebt
