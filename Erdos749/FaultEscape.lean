import Erdos749.FaultProjection

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

lemma compression (hf : F.Nonempty) (h : 2^b*(labels W i).card ≤ 2^a*F.card) :
    (b:ℝ) ≤ lost W i + a := by
  have hp := label_pos hf W i
  have hu := card_pos.mpr hf
  have hh : (2:ℝ)^b * (labels W i).card ≤ 2^a * (F.card:ℝ) := by exact_mod_cast h
  have he := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at he
  rw [lost,log_div (by positivity) (by positivity),← sub_le_iff_le_add,
    le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith

theorem scarcity (h : height F ≤ C) (hf : F.Nonempty) (W : Tower F)
    (r m : ℕ) :
    #{i ∈ range m | 2^(2^i)*(labels W i).card^r ≤ F.card^r} ≤ r*budget C := by
  let V := (range m).filter fun i => 2^(2^i)*(labels W i).card^r ≤ F.card^r
  have he : (V.card:ℝ) ≤ (r:ℝ)*∑ i ∈ range m, lost W i/2^i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (show V ⊆ range m from filter_subset ..)
        (fun i _ _ => div_nonneg (lost_nonneg W i) (by positivity))) (Nat.cast_nonneg r))
    rw [mul_sum]
    have hc : (V.card:ℝ) = ∑ _i ∈ V, (1:ℝ) := by simp
    rw [hc]
    apply sum_le_sum
    intro i hi
    have hu := card_pos.mpr hf
    have hp := label_pos hf W i
    have hh : (2:ℝ)^(2^i) * (labels W i).card^r ≤ (F.card:ℝ)^r := by
      exact_mod_cast (mem_filter.mp hi).2
    have hv := log_le_log (by positivity) hh
    rw [log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hv
    push_cast at hv
    rw [lost,log_div (by positivity) (by positivity),← mul_div_assoc,← mul_div_assoc,
      le_div_iff₀ (by positivity),le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
    linarith
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_left (projection h W m)
    (Nat.cast_nonneg r))

/-- The window can start at any scale, including one selected after
seeing the whole set. Multipliers here are cardinalities, not logs. -/
theorem escape (h : height F ≤ C) (hf : F.Nonempty) (W : Tower F) (a : ℕ) :
    ∃ i, a ≤ i ∧ i ≤ a+budget C+2 ∧
      2^(2^a)*F.card < 2^(2^i)*(labels W i).card := by
  by_contra! hh
  let m := a+budget C+3
  have h₁ : ∑ i ∈ Ico a m, lost W i/2^i ≤ budget C := by
    apply le_trans _ (projection h W m)
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => div_nonneg (lost_nonneg W i) (by positivity))
  have h₂ : (budget C:ℝ)+3 ≤ (∑ i ∈ Ico a m, lost W i/2^i) +
      ∑ i ∈ Ico a m, (2:ℝ)^a/2^i := by
    have hc : (budget C:ℝ)+3 = ∑ _i ∈ Ico a m, (1:ℝ) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one,
        show m-a = budget C+3 by unfold m;omega]
      push_cast; rfl
    rw [hc,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hp := compression hf (hh i hl (by unfold m at hu;omega))
    push_cast at hp
    rw [← add_div,le_div_iff₀ (by positivity),one_mul]
    exact hp
  linarith [geometric_slice (a:=a) (m:=m) (S:=Ico a m) (Subset.refl _)]

end Erdos749.Fault
