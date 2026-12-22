import Erdos749.FaultGrade

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

def budget (C : ℕ) := (Nat.log 2 C+1)*span C + 6

lemma bare_total (h : height F ≤ C) (W : Tower F) (x m : ℕ) :
    ∑ i ∈ range m, (bare W C i x:ℝ)/2^i ≤ ↑((Nat.log 2 C+1)*span C : ℕ) := by
  let f := fun i => grade W i x
  have hh : ∀ i ∈ range m, f i ∈ range (Nat.log 2 C+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (grade_bound h W i x))
  rw [← sum_fiberwise_of_maps_to hh]
  apply le_trans (sum_le_card_nsmul _ _ (span C:ℝ) ?_)
  · rw [card_range,nsmul_eq_mul,Nat.cast_mul]
  intro k _
  exact one_grade W x C (filter_subset ..) (k:=k) (fun _ hi => (mem_filter.mp hi).2)

lemma weighted_six (m : ℕ) : ∑ i ∈ range m, ((i:ℝ)+2)/2^i ≤ 6 := by
  have hh : ∑ i ∈ range m, ((i:ℝ)+2)/2^i + (2*(m:ℝ)+6)/2^m = 6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,pow_succ,Nat.cast_add,Nat.cast_one]
      convert ih using 1
      field_simp
      ring
  exact le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) hh

lemma error_total (h : height F ≤ C) (W : Tower F) (m : ℕ) :
    ∑ x ∈ F, ∑ i ∈ range m, ((noise W C i x:ℝ)+1)/2^i ≤ F.card*6 := by
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_six m)
    (Nat.cast_nonneg (α:=ℝ) F.card))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := (Nat.cast_le (α:=ℝ)).mpr (total_noise h W i)
  push_cast at hh
  linarith

def light (W : Tower F) (i x : ℕ) := log (volume W i x) / log 2

lemma light_le (W : Tower F) (i C : ℕ) (hx : x ∈ F) :
    light W i x ≤ bare W C i x + ((noise W C i x:ℝ)+1) := by
  have hp := volume_pos W i hx
  have he : log (volume W i x) ≤ log ((2:ℝ)^(bits W i x+1)) :=
    log_le_log (by positivity) (by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (volume W i x)).le)
  rw [Real.log_pow] at he
  have hh : bits W i x ≤ bare W C i x + noise W C i x := by unfold bare; omega
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  rw [← add_assoc]
  exact_mod_cast Nat.add_le_add_right hh 1

/-- Uniform entropy budget on every chain and every finite horizon. -/
theorem entropy (h : height F ≤ C) (W : Tower F) (m : ℕ) :
    ∑ x ∈ F, ∑ i ∈ range m, light W i x/2^i ≤ (F.card:ℝ)*budget C := by
  have hb : ∑ x ∈ F, ∑ i ∈ range m, (bare W C i x:ℝ)/2^i ≤
      (F.card:ℝ)*↑((Nat.log 2 C+1)*span C : ℕ) :=
    (sum_le_card_nsmul _ _ _ (fun x _ => bare_total h W x m)).trans_eq (nsmul_eq_mul ..)
  apply le_trans _ ((add_le_add hb (error_total h W m)).trans_eq
    (by rw [← mul_add,budget,Nat.cast_add,Nat.cast_ofNat]))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (light_le W i C hx) (by positivity)

end Erdos749.Fault
