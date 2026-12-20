import Erdos749.CubicConv

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! The scale J is much larger than endpoint errors O(1/n).
Its first difference also has a sign and a quantitative bound. -/

def b (i : ℕ) := central i ^ 2
def J := b ⋆₀ b
def step (a : Seq) (i : ℕ) := ((i:ℝ)+1)*a (i+1)-i*a i

lemma c_step (n) : step central n = central n/2 := by
  unfold step
  linarith only [central_step n]

lemma b_nonneg (i) : 0 ≤ b i := sq_nonneg _
lemma b_upper (i : ℕ) : ((i:ℝ)+1)*b i ≤ 1 := central_sq i

lemma b_step (i) : 0 ≤ step b i ∧ step b i ≤ b i/4 := by
  have he : ((i:ℝ)+1)*step b i = b i/4 := by
    unfold step b
    linarith only [congrArg (· ^ 2) (central_step i)]
  have hp := b_nonneg i
  constructor
  · exact nonneg_of_mul_nonneg_right (by rw [he]; positivity) (by positivity)
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    rw [he]
    nlinarith

lemma b_lower (i : ℕ) : 1/4 ≤ ((i:ℝ)+1)*b i := by
  have hh (n : ℕ) : 1/4 ≤ ((n:ℝ)+1)*b (n+1) := by
    induction n with
    | zero => norm_num [b,central]
    | succ n ih =>
      have he := (b_step (n+1)).1
      unfold step at he
      push_cast at he ⊢
      linarith
  cases i with
  | zero => norm_num [b,central]
  | succ i =>
    push_cast
    linarith only [hh i,b_nonneg (i+1)]

lemma c_lower (i : ℕ) : 1/4 ≤ ((i:ℝ)+1)*central i :=
  (b_lower i).trans (mul_le_mul_of_nonneg_left
    (by unfold b; nlinarith [central_pos i,central_le i]) (by positivity))

lemma J_nonneg (n) : 0 ≤ J n := by
  unfold J conv
  exact sum_nonneg fun p _ => mul_nonneg (b_nonneg p.1) (b_nonneg p.2)

lemma conv_step (a d : Seq) (n) :
    step (a ⋆₀ d) n = (step a ⋆₀ d) n + (a ⋆₀ step d) n := by
  have he := diff_step a d n
  simp only [sum_sub_distrib,sum_add_distrib] at he
  rw [diff] at he
  change _ = (step a ⋆₀ d) n + (a ⋆₀ step d) n - (a ⋆₀ d) n at he
  unfold step
  unfold step at he
  linarith only [he]

lemma J_step (i) : 0 ≤ step J i ∧ step J i ≤ J i/2 := by
  rw [J,conv_step,conv_comm b (step b)]
  have hl : 0 ≤ (step b ⋆₀ b) i :=
    sum_nonneg fun p _ => mul_nonneg (b_step p.1).1 (b_nonneg p.2)
  have he : 4*(step b ⋆₀ b) i ≤ (b ⋆₀ b) i := by
    rw [conv,Finset.mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(b_step p.1).2]) (b_nonneg _)
  constructor <;> linarith

lemma J_le (i) : J i ≤ central i := by
  induction i with
  | zero => norm_num [J,via_range,b,central]
  | succ i ih =>
    have he := (J_step i).2
    unfold step at he
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    rw [central_step]
    linarith only [he,mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (i:ℝ)+1/2)]

lemma J_zero : Tendsto J atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds central_zero J_nonneg J_le

lemma J_large : Tendsto (fun n : ℕ => ((n:ℝ)+1)*J n) atTop atTop := by
  have he (n : ℕ) : (∑ i ∈ range n, 1 / ((i:ℝ)+1)) / 16 ≤ ((n:ℝ)+1)*J n := by
    have hh : ∑ i ∈ range n, 1 / ((i:ℝ)+1) ≤ ∑ i ∈ range (n+1), 1 / ((i:ℝ)+1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    apply le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 16))
    rw [sum_div,J,via_range,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi := b_lower i
    have hn : 1/4 ≤ ((n:ℝ)+1)*b (n-i) := by
      exact (b_lower (n-i)).trans (mul_le_mul_of_nonneg_right
        (by gcongr; exact Nat.sub_le _ _) (b_nonneg _))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    field_simp
    linarith only [mul_le_mul hi hn (by norm_num) (by positivity : 0 ≤ ((i:ℝ)+1)*b i)]
  exact tendsto_atTop_mono he (Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_div_const
    (by norm_num))

end Erdos749.Moment.Cubic
