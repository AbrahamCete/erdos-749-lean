import Erdos749.FaultAverage

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

def storm (W : Tower F) (C i t : ℕ) := F.filter fun x => i+t < noise W C i x

lemma storm_bound (h : height F ≤ C) (W : Tower F) (i t : ℕ) :
    (2:ℝ)^t*(storm W C i t).card ≤ (F.card:ℝ)*(((i:ℝ)+2)/2^i) := by
  have hh : (storm W C i t).card*2^(i+t) ≤ (i+1)*F.card := by
    refine le_trans ?_ (growth h W i)
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show storm W C i t ⊆ F from filter_subset ..) (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum fun x hx => by
      have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_filter.mp hx).2
      omega
  have he := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [pow_add] at he
  linarith [Nat.cast_nonneg (α:=ℝ) F.card]

def load (W : Tower F) (m x : ℕ) := ∑ i ∈ range m, light W i x/2^i

lemma quiet (W : Tower F) (h : height F ≤ C) (hx : x ∈ F)
    (hu : ∀ i < m, noise W C i x ≤ i+t) :
    load W m x ≤ (budget C:ℝ)+2*t := by
  have he : ∑ i ∈ range m, (t:ℝ)/2^i ≤ 2*t := by
    have hh := geometric_slice (a:=0) (m:=m) (S:=range m)
      (fun i hi => mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp hi⟩)
    simp only [pow_zero] at hh
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg t))
    rw [mul_sum]
    simp only [← mul_div_assoc,mul_one,le_refl]
  refine le_trans ?_ ((add_le_add (add_le_add (bare_total h W x m)
    (weighted_six m)) he).trans_eq ?_)
  · rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hh := (Nat.cast_le (α:=ℝ)).mpr (hu i (mem_range.mp hi))
    rw [Nat.cast_add] at hh
    rw [← add_div,← add_div]
    refine div_le_div_of_nonneg_right ((light_le W i C hx).trans ?_) (by positivity)
    linarith
  rw [budget,Nat.cast_add,Nat.cast_ofNat]

/-- Exponential tail for the *pointwise* sum of conditional information
over the whole chain. The bound is uniform in the number of cuts. -/
theorem outlier (h : height F ≤ C) (W : Tower F) (m t : ℕ) :
    2^t*#{x ∈ F | (budget C:ℝ)+2*t < load W m x} ≤ 6*F.card := by
  let X := F.filter fun x => (budget C:ℝ)+2*t < load W m x
  have he : X.card ≤ ∑ i ∈ range m, (storm W C i t).card := by
    apply Harbor.by_cover
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    have hn : ¬ ∀ i < m, noise W C i x ≤ i+t :=
      fun h' => hh.not_ge (quiet W h hx h')
    push Not at hn
    obtain ⟨i,hi,hu⟩ := hn
    exact ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hx,hu⟩⟩
  apply (Nat.mul_le_mul_left _ he).trans
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,mul_sum,Nat.cast_mul,
    Nat.cast_ofNat,mul_comm (6:ℝ)]
  apply le_trans (sum_le_sum fun i _ => storm_bound h W i t)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (weighted_six _) (Nat.cast_nonneg _)

end Erdos749.Fault
