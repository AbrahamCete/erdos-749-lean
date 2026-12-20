import Erdos749.MarkedCross

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

variable {a : Coin} {H : Seq} {K t : ℝ} {S : Finset ℕ} {N n B : ℕ}

def heavy (a : Coin) (t : ℝ) (i : ℕ) := if t < a.p i then a.p i else 0

def tiny (a : Coin) (t : ℝ) (n : ℕ) :=
  (slots n).filter fun i => 0 < a.prob n i ∧ a.p i ≤ t ∧ a.p (n-i) ≤ t

def bad (a : Coin) (t : ℝ) (N : ℕ) :=
  (range N).filter fun n => n%2 = 1 ∧ (tiny a t n).card ≤ 1

lemma heavy_pos (a : Coin) (t : ℝ) (i : ℕ) : 0 ≤ heavy a t i := by
  unfold heavy
  split
  · exact a.pos _
  · exact le_rfl

lemma heavy_budget (a : Coin) (ht : 0 < t) (h : B ≤ N) :
    budget (heavy a t) N ≤ budget a.p B + (en N a.p - en B a.p)/t := by
  rw [budget,budget,← sum_range_add_sum_Ico _ h,en,en,← sum_Ico_eq_sub _ h]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · unfold heavy
    split
    · exact le_rfl
    · exact a.pos _
  rw [le_div_iff₀ ht,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  unfold heavy
  split_ifs with ha
  · rw [sq]
    exact mul_le_mul_of_nonneg_left ha.le (a.pos _)
  · rw [zero_mul]
    exact sq_nonneg _

lemma Spec.bad_sum (s : Spec a H K) (hn : n%2 = 1) (ht : (tiny a t n).card ≤ 1) :
    1/2 ≤ (heavy a t ⋆₀ a.p) n + 2*H n := by
  have hh : a.total n ≤ (heavy a t ⋆₀ a.p) n + ∑ i ∈ tiny a t n, a.prob n i := by
    rw [cross_sum _ _ hn,tiny,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hp := a.prob_pos n i
    have hu := mul_nonneg (heavy_pos a t i) (a.pos (n-i))
    have hv := mul_nonneg (a.pos i) (heavy_pos a t (n-i))
    split_ifs with h
    · linarith only [hu,hv]
    by_cases hq : 0 < a.prob n i
    · by_cases hi' : t < a.p i
      · rw [heavy,ite_eq_left hi',Coin.prob]
        linarith only [hv]
      · have hk : t < a.p (n-i) := lt_of_not_ge fun hx => h ⟨hq,le_of_not_gt hi',hx⟩
        rw [show heavy a t (n-i) = a.p (n-i) by simp [heavy,hk],Coin.prob]
        linarith only [hu]
    · linarith only [hu,hv,hq]
  have hi := sum_le_card_nsmul (tiny a t n) (a.prob n) (1/1000+H n)
    (fun i hi => s.small n i (mem_filter.mp hi).1)
  rw [nsmul_eq_mul] at hi
  have hc : ((tiny a t n).card:ℝ) ≤ 1 := by exact_mod_cast ht
  linarith only [s.odd n hn,hh,hi,mul_le_of_le_one_left
    (add_nonneg (by norm_num : (0:ℝ) ≤ 1/1000) (s.pos n)) hc]

lemma Spec.bad_count (s : Spec a H K) (t : ℝ) (N : ℕ) :
    ((bad a t N).card:ℝ) ≤
      2 * budget (heavy a t) N * budget a.p N + 4 * budget H N := by
  have hs : bad a t N ⊆ range N := filter_subset _ _
  have hh := sum_le_sum (s := bad a t N) fun i hi =>
    s.bad_sum (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Finset.mul_sum] at hh
  have hb : ∑ i ∈ bad a t N, H i ≤ budget H N :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => s.pos _
  linarith only [hh,hb,cross_budget a (heavy_pos a t) hs]

lemma Spec.good (s : Spec a H K) (hn : n%2 = 1) (hh : 1 < (tiny a t n).card) :
    powers a 2 n ≤ 40 * t^2 + 24*H n := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
  have hs (i) (hi : i ∈ tiny a t n) : a.prob n i ≤ t^2 := by
    obtain ⟨_,_,h1,h2⟩ := mem_filter.mp hi
    rw [Coin.prob,sq]
    exact mul_le_mul h1 h2 (a.pos _) ((a.pos _).trans h1)
  have hc := s.sparse n hn i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
    (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
  linarith only [hc,hs i hi,hs j hj]

end Erdos749.Moment.Marked
