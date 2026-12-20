import Erdos749.CubicHarmonic

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! The four initial corrections force legal probabilities at the
small vertices, without changing the mean correction after index 3. -/

def B (n : ℕ) : ℝ := [-5/2,-5/4,-41/64,-27/128].getD n 0
def G : Seq := (3/2:ℝ) • J + B
def d := diff (central ⋆₀ G)
def p : Seq := (2:ℝ) • central + d

lemma B_zero {n : ℕ} (h : 4 ≤ n) : B n = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm]
  rfl

lemma G_late {n : ℕ} (h : 4 ≤ n) : G n = 3/2*J n := by simp [G,B_zero h]

lemma mean_id : central ⋆₀ d = G := by
  rw [d,← diff_right,← conv_assoc,cc,unit_diff]

lemma square_id : d ⋆₀ d = diff (G ⋆₀ G) := by
  rw [show d ⋆₀ d = diff (central ⋆₀ G) ⋆₀ d from rfl,← diff_conv,
    conv_comm central G,conv_assoc,mean_id]

lemma profile_id (n : ℕ) :
    (p ⋆₀ p) n = 4+4*G n + diff (G ⋆₀ G) n := by
  have he : p ⋆₀ p = (2:ℝ) • ((2:ℝ) • (central ⋆₀ central) + d ⋆₀ central) +
      ((2:ℝ) • (central ⋆₀ d) + d ⋆₀ d) := by
    unfold p
    rw [conv_add,conv_scale,conv_comm _ central,conv_comm _ d,conv_add,conv_add,conv_scale,conv_scale,
      conv_comm d central]
  rw [he,cc,conv_comm d central,mean_id,square_id]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma J_diff (n : ℕ) :
    -(1/2) ≤ ((n:ℝ)+1)*diff (central ⋆₀ J) (n+1) ∧
      ((n:ℝ)+1)*diff (central ⋆₀ J) (n+1) ≤ 0 := by
  rw [diff_step]
  have h₁ : ∑ p ∈ antidiagonal n, -(central p.1*central p.2)/2 = (-(1/2):ℝ) := by
    rw [← sum_div,sum_neg_distrib]
    change -(central ⋆₀ central) n /2 = _
    rw [cc]
    ring
  constructor
  · rw [← h₁]
    refine sum_le_sum fun p _ => ?_
    have he := (J_step p.2).1
    unfold step at he
    linarith only [congrArg (· * J p.2) (central_step p.1),
      mul_nonneg (central_pos p.1).le he,
      mul_le_mul_of_nonneg_left (J_le p.2) (central_pos p.1).le]
  · refine sum_nonpos fun p _ => ?_
    have he := (J_step p.2).2
    unfold step at he
    linarith only [congrArg (· * J p.2) (central_step p.1),
      mul_le_mul_of_nonneg_left he (central_pos p.1).le]

lemma diff_c (n : ℕ) : ((n:ℝ)+1)*diff central (n+1) = -(central n)/2 := by
  rw [diff]
  linarith only [central_step n]

lemma edge_bound {n : ℕ} (hn : 6 ≤ n) :
    0 ≤ (n:ℝ)*(B ⋆₀ diff central) n ∧ (n:ℝ)*(B ⋆₀ diff central) n ≤ 5/2 := by
  have he : (B ⋆₀ diff central) n = ∑ i ∈ range 4, B i*diff central (n-i) := by
    rw [via_range]
    exact (sum_subset (range_mono (by omega)) fun i _ hi => by
      rw [B_zero (by simp at hi; omega),zero_mul]).symm
  have h₀ (i : ℕ) (hi : i ∈ range 4) :
      0 ≤ (n:ℝ)*(B i*diff central (n-i)) ∧ (n:ℝ)*(B i*diff central (n-i)) ≤ -(B i)/2 := by
    have hm := mem_range.mp hi
    have hb : B i ≤ 0 := by interval_cases i <;> norm_num [B,List.getD]
    obtain ⟨j,hj⟩ : ∃ j, n-i = j+1 := ⟨n-i-1,by omega⟩
    have ht : central j ≤ 1/2 := (central_anti (show 1 ≤ j by omega)).trans_eq (by norm_num [central])
    have hn' : (n:ℝ) ≤ 2*((j:ℝ)+1) := by exact_mod_cast (show n ≤ 2*(j+1) by omega)
    rw [hj]
    have hd := diff_c j
    have hs : diff central (j+1) ≤ 0 := sub_nonpos.mpr (central_anti (by omega))
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg_of_nonpos_of_nonpos hb hs)
    · apply le_trans (mul_le_mul_of_nonneg_right hn' (mul_nonneg_of_nonpos_of_nonpos hb hs))
      linarith only [congrArg (· * B i) hd,mul_le_mul_of_nonpos_left ht hb]
  rw [he,Finset.mul_sum]
  constructor
  · exact sum_nonneg fun i hi => (h₀ i hi).1
  · apply le_trans (sum_le_sum (fun i hi => (h₀ i hi).2))
    norm_num [sum_range_succ,B,List.getD]

lemma d_bounds {n : ℕ} (hn : 6 ≤ n) : -(3/4) ≤ (n:ℝ)*d n ∧ (n:ℝ)*d n ≤ 5/2 := by
  have he : d n = 3/2*diff (central ⋆₀ J) n + (B ⋆₀ diff central) n := by
    rw [d,diff_conv,G,conv_add,conv_scale,← diff_conv,conv_comm (diff central) B]
    simp
  have h₁ : -(1/2) ≤ (n:ℝ)*diff (central ⋆₀ J) n ∧ (n:ℝ)*diff (central ⋆₀ J) n ≤ 0 := by
    cases n with
    | zero => omega
    | succ n => simpa only [Nat.cast_add,Nat.cast_one] using J_diff n
  have h₂ := edge_bound hn
  rw [he]
  constructor <;> linarith

end Erdos749.Moment.Cubic
