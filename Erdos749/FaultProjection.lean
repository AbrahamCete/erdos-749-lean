import Erdos749.FaultAverage

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

def labels (W : Tower F) (i : ℕ) := F.image (W.read i)

def lost (W : Tower F) (i : ℕ) :=
  log ((F.card:ℝ)/(labels W i).card) / log 2

lemma label_pos (hF : F.Nonempty) (W : Tower F) (i : ℕ) : 0 < (labels W i).card :=
  card_pos.mpr (hF.image _)

lemma lost_nonneg (W : Tower F) (i : ℕ) : 0 ≤ lost W i := by
  rcases F.eq_empty_or_nonempty with h|h
  · rw [lost,card_eq_zero.mpr h,Nat.cast_zero,zero_div,log_zero,zero_div]
  have hp := label_pos h W i
  have he : 1 ≤ (F.card:ℝ)/(labels W i).card := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact Nat.cast_le.mpr card_image_le
  exact div_nonneg (log_nonneg he) (log_pos (by norm_num)).le

lemma read_count (F : Finset ℕ) (p : ℕ → ℕ) (u : ℝ) :
    ∑ x ∈ F, u/(row F p x).card = (F.image p).card*u := by
  have hh : ∀ x ∈ F, p x ∈ F.image p := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hh]
  refine Eq.trans (sum_congr rfl (g:=fun _ => u) ?_) ?_
  · intro a ha
    let P := F.filter fun x => p x = a
    have hp : P.Nonempty := by
      obtain ⟨x,hx,he⟩ := mem_image.mp ha
      exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    have hv (x : ℕ) (hx : x ∈ P) : (row F p x).card = P.card := by
      rw [row,(mem_filter.mp hx).2]
    change ∑ x ∈ P, _ = _
    rw [sum_congr rfl (g:=fun _ => u/P.card) (fun x hx => by rw [hv x hx]),
      sum_const,nsmul_eq_mul]
    have := card_pos.mpr hp
    field_simp
  rw [sum_const,nsmul_eq_mul]

/-- Entropy is at least the logarithmic compression of the support,
even for extremely nonuniform fibres. -/
lemma quotient_bound (F : Finset ℕ) (p : ℕ → ℕ) :
    F.card*(log ((F.card:ℝ)/(F.image p).card) / log 2) ≤
      ∑ x ∈ F, log (row F p x).card/log 2 := by
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  let r := (F.card:ℝ)/(F.image p).card
  have hp := card_pos.mpr (h.image p)
  have hf := card_pos.mpr h
  have hr : 0 < r := by unfold r; positivity
  have hc : ∑ x ∈ F, r/(row F p x).card = (F.card:ℝ) := by
    rw [read_count]; unfold r;field_simp
  have he : ∑ x ∈ F, (log r - log ((row F p x).card)) ≤
      ∑ x ∈ F, (r/(row F p x).card - 1) := by
    apply sum_le_sum
    intro x hx
    have := card_pos.mpr (show (row F p x).Nonempty from ⟨x,row_self hx⟩)
    rw [← log_div hr.ne' (by positivity)]
    exact log_le_sub_one_of_pos (by positivity)
  rw [sum_sub_distrib,sum_sub_distrib,hc,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,sub_self,sub_nonpos] at he
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (log_pos (by norm_num)).le

lemma count_rows (W : Tower F) (i : ℕ) (u : ℝ) :
    ∑ x ∈ F, u/volume W i x = (labels W i).card*u := read_count F (W.read i) u

lemma support_loss (W : Tower F) (i : ℕ) :
    F.card*lost W i ≤ ∑ x ∈ F, light W i x := quotient_bound F (W.read i)

/-- A nonlocal bound on the actual distinct projection counts of
any ordered bounded-representation set, along any additive tower. -/
theorem projection (h : height F ≤ C) (W : Tower F) (m : ℕ) :
    ∑ i ∈ range m, lost W i/2^i ≤ budget C := by
  rcases F.eq_empty_or_nonempty with he|he
  · have hz (i : ℕ) : lost W i = 0 := by
      rw [lost,card_eq_zero.mpr he,Nat.cast_zero,zero_div,log_zero,zero_div]
    simp only [hz,zero_div,sum_const_zero]
    positivity
  have hf := card_pos.mpr he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (F.card:ℝ))
  rw [mul_sum]
  apply le_trans _ (entropy h W m)
  rw [sum_comm (s:=F)]
  apply sum_le_sum
  intro i _
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (support_loss W i) (by positivity)

end Erdos749.Fault
