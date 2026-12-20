import Erdos749.OctaKernel

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! The matching positive local law has unchanged marked moments
through three hits and half of every specified four-hit moment. -/

open Marked Exposure

variable {u : ℝ} {n K : ℕ}

def factor (j : ℕ) : ℝ := if j ≤ 3 then 1 else if j = 4 then 1/2 else 0
def limit (u : ℝ) (k : ℕ) :=
  ∑ j ∈ range 6, (-1:ℝ)^j * factor (j+k) * limitE u j

lemma factor_top (j) (hj : 4 < j) : factor j = 0 := by
  simp [factor,show ¬j ≤ 3 by omega,show j ≠ 4 by omega]

lemma limit_zero (u : ℝ) : limit u 0 = (2-u)/3 + (2-u)^4/48 := by
  norm_num [limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
  ring

lemma limit_pos (hu : u < 2) {k : ℕ} (hk : k ∈ range 5) : 0 < limit u k := by
  have ht := sub_pos.mpr hu
  rw [mem_range] at hk
  interval_cases k
  · rw [limit_zero]; positivity
  · convert (show (0:ℝ) < 1/3+(2-u)^3/12 by positivity) using 1
    norm_num [limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
    ring
  · convert (show (0:ℝ) < (2-u)^2/4 by positivity) using 1
    norm_num [limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
    ring
  · convert (show (0:ℝ) < (2-u)/2 by positivity) using 1
    norm_num [limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
    ring
  · norm_num [limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]

def weights (u : ℝ) (n : ℕ) :=
  invert (slots n) (entry ((profile u).prob n) factor)

lemma four_top (u n) (S : V) (hs : 4 < S.card) : weights u n S = 0 := by
  rw [weights,invert]
  refine sum_eq_zero fun T ht => ?_
  have h := hs.trans_le (card_le_card (mem_filter.mp ht).2)
  simp [entry,factor_top _ h]

lemma four_empty (hu : 0 ≤ u) :
    Tendsto (fun n => weights u n ∅) atTop (𝓝 (limit u 0)) := by
  have he (n) : weights u n ∅ = Marked.coeff ((profile u).prob n) factor (slots n) 0 := by
    rw [weights,invert_coeff _ _ (empty_subset _) (fun j hj => factor_top j (by omega))]
    simp
  simp_rw [he]
  exact tendsto_finsetSum _ fun j _ => (full_limit hu j).const_mul _

lemma four_late (hu : 0 ≤ u) (hh : u < 2) :
    ∀ᶠ n in atTop, ∀ S ⊆ slots n, 0 ≤ weights u n S := by
  have he : ∀ᶠ n in atTop, ∀ k ∈ range 5, ∀ S ⊆ slots n, S.card ≤ 4 →
      0 < Marked.coeff ((profile u).prob n) factor (slots n \ S) k := by
    rw [Finset.eventually_all]
    intro k hk
    let f := fun n S => Marked.coeff ((profile u).prob n) factor (slots n \ S) k
    have hex (n : ℕ) : ∃ S ⊆ slots n, S.card ≤ 4 ∧
        (0 < f n S → ∀ T ⊆ slots n, T.card ≤ 4 → 0 < f n T) := by
      by_cases h : ∀ T ⊆ slots n, T.card ≤ 4 → 0 < f n T
      · exact ⟨∅,empty_subset _,by simp,fun _ => h⟩
      push Not at h
      obtain ⟨T,ht,hc,hf⟩ := h
      exact ⟨T,ht,hc,fun he => (not_lt_of_ge hf he).elim⟩
    choose D hD hc hl using hex
    have ht : Tendsto (fun n => f n (D n)) atTop (𝓝 (limit u k)) :=
      tendsto_finsetSum _ fun j _ =>
        (erased_limit hu hD (fun n => (hc n).trans (by decide)) j).const_mul _
    filter_upwards [ht.eventually (lt_mem_nhds (limit_pos hh hk))] with n hn using hl n hn
  filter_upwards [he] with n hn
  intro S hs
  by_cases hc : 4 < S.card
  · rw [four_top u _ _ hc]
  rw [weights,invert_coeff _ _ hs (fun j hj => factor_top j (by omega))]
  exact mul_nonneg (prod_nonneg fun _ _ => Coin.prob_pos _ _ _)
    (hn S.card (mem_range.mpr (by omega)) S hs (by omega)).le

end Erdos749.Moment.Octa
