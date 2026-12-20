import Erdos749.MarkedBounds

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! The global deterministic restrictions left by an eventual degree-three
marked marginal law. A finite initial segment is charged once; profiles
may have zeros and need not be monotone or regularly varying. -/

variable {a : Coin} {n i j : ℕ} {H : Seq} {K : ℝ}

structure Spec (a : Coin) (H : Seq) (K : ℝ) : Prop where
  pos : ∀ n, 0 ≤ H n
  size : 10 ≤ K
  cap : ∀ n, (a.p ⋆₀ a.p) n ≤ K
  err : ∀ n, ((a.p ⋆₀ a.p) n - 4)^2 ≤ powers a 2 n/16 + 260*(H n + (midProb a n)^2)
  odd : ∀ n, n%2 = 1 → 1 ≤ a.total n + H n
  small : ∀ n, ∀ i ∈ slots n, a.prob n i ≤ 1/1000 + H n
  sparse : ∀ n, n%2 = 1 → ∀ i ∈ slots n, ∀ j ∈ slots n, i ≠ j →
    0 < a.prob n i → 0 < a.prob n j →
      powers a 2 n ≤ 20 * (a.prob n i + a.prob n j) + 24*H n

lemma early (a : Coin) (n) :
    powers a 2 n ≤ a.total n ∧ a.total n ≤ (n:ℝ)+1 ∧
    0 ≤ (a.p ⋆₀ a.p) n ∧ (a.p ⋆₀ a.p) n ≤ (n:ℝ) + 1 := by
  refine ⟨sum_le_sum fun i _ => ?_,?_,?_⟩
  · rw [sq]
    exact mul_le_of_le_one_left (a.prob_pos _ _) (a.prob_le _ _)
  · calc
      _ ≤ ∑ _ ∈ slots n, (1:ℝ) := sum_le_sum fun _ _ => a.prob_le _ _
      _ ≤ _ := by
        simp only [slots,sum_const,card_range,nsmul_eq_mul,mul_one]
        exact_mod_cast show (n+1)/2 ≤ n+1 by omega
  · rw [via_range]
    refine ⟨sum_nonneg fun _ _ => a.prob_pos _ _,?_⟩
    simpa [Coin.prob] using sum_le_sum (s := range (n+1)) fun i _ => a.prob_le n i

lemma padded (hH : ∀ n, 0 ≤ H n) (h : ∀ᶠ n in atTop, Fits a H n) :
    ∃ B : ℕ, Spec a (fun n => H n + if n < B then ((B:ℝ)+10)^2 else 0) (B+10) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  have hp (n) : n < B → (n:ℝ)+1 ≤ B := fun h => by exact_mod_cast h
  have hb : (B:ℝ)+1 ≤ ((B:ℝ)+10)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) B]
  refine ⟨B,fun n => add_nonneg (hH n) (by split <;> positivity),
    by linarith [Nat.cast_nonneg (α := ℝ) B],?_,?_,?_,?_,?_⟩
  · intro n
    by_cases hn : n < B
    · linarith only [(early a n).2.2.2,hp n hn]
    obtain ⟨_,w,hw,_⟩ := hB n (le_of_not_gt hn)
    rw [split_sum]
    nlinarith only [hw.total.2,(mid_range a n).1,(mid_range a n).2,Nat.cast_nonneg (α := ℝ) B]
  · intro n
    split_ifs with hn
    · obtain ⟨ha,hb'⟩ := (early a n).2.2
      have hh : ((a.p ⋆₀ a.p) n - 4)^2 ≤ ((B:ℝ)+10)^2 := by
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (by positivity : 0 ≤ (B:ℝ)+10),abs_le]
        constructor <;> linarith only [ha,hb',hp n hn,Nat.cast_nonneg (α := ℝ) B]
      linarith only [hh,squares_pos a n,hH n,sq_nonneg (midProb a n),sq_nonneg ((B:ℝ)+10)]
    · rw [add_zero]
      exact (hB n (le_of_not_gt hn)).error (hH n)
  · intro n ho
    split_ifs with hn
    · linarith only [hb,hp n hn,hH n,total_pos a n,Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨_,w,hw,hh⟩ := hB n (le_of_not_gt hn)
    simp [midProb,ho] at hh
    linarith only [hw.total.1,hh]
  · intro n i hi
    split_ifs with hn
    · linarith only [hb,hp n hn,hH n,a.prob_le n i,Nat.cast_nonneg (α := ℝ) n]
    linarith only [(hB n (le_of_not_gt hn)).1 i hi,hH n]
  · intro n ho i hi j hj hne hpi hpj
    split_ifs with hn
    · linarith only [hb,hp n hn,hH n,(early a n).1,(early a n).2.1,hpi,hpj,
        Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hl,w,hw,hh⟩ := hB n (le_of_not_gt hn)
    simp [midProb,ho] at hh
    linarith only [hw.sparse hl hi hj hne hpi hpj,hh]

end Erdos749.Moment.Marked
