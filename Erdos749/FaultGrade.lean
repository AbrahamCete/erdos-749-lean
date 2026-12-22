import Erdos749.FaultPressure

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

def bare (W : Tower F) (C i x : ℕ) := bits W i x - noise W C i x

lemma toll_log (C j : ℕ) :
    toll C j ≤ 2^(j+(Nat.log 2 C+3)) := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C
  rw [pow_succ] at hh
  rw [toll,pow_add,pow_add,mul_comm (2^j)]
  exact Nat.mul_le_mul_right _ (by norm_num;omega)

lemma geometric_slice (hs : S ⊆ Ico a m) :
    ∑ i ∈ S, (2:ℝ)^a/2^i ≤ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  rcases le_total a m with h|h
  · have hh : ∑ i ∈ Ico a m, (2:ℝ)^a/2^i + 2*(2:ℝ)^a/2^m = 2 := by
      clear hs
      induction m, h using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [sum_Ico_succ_top hm,pow_succ]
        convert ih using 1
        field_simp
        ring
    exact le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) hh
  rw [Ico_eq_empty_of_le h,sum_empty]; norm_num

def span (C : ℕ) := 2*(Nat.log 2 C+3)+2

lemma one_grade (W : Tower F) (x C : ℕ) (hs : S ⊆ range m)
    (hg : ∀ i ∈ S, grade W i x = k) :
    ∑ i ∈ S, (bare W C i x:ℝ)/2^i ≤ span C := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty];positivity
  let j := S.min' h
  let d := Nat.log 2 C + 3
  have hj : j ∈ S := min'_mem S h
  have hmin (i : ℕ) (hi : i ∈ S) : j ≤ i := min'_le S i hi
  have he : (∑ i ∈ S with i < j+d, (bare W C i x:ℝ)/2^i) ≤ d*2 := by
    have hu : (S.filter fun i => i < j+d) ⊆ Ico j (j+d) := by
      intro i hi
      obtain ⟨hl,hr⟩ := mem_filter.mp hi
      exact mem_Ico.mpr ⟨hmin i hl,hr⟩
    have hh := card_le_card hu
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hh
    refine le_trans (sum_le_card_nsmul _ _ (2:ℝ) ?_) ?_
    swap
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by norm_num)
    intro i _
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.sub_le _ _).trans (bits_max W i x) : bare W C i x ≤ 2*2^i)
  have ht : (∑ i ∈ S with ¬i < j+d, (bare W C i x:ℝ)/2^i) ≤ 2 := by
    refine le_trans (sum_le_sum ?_) (geometric_slice (a:=j+d) (m:=m) ?_)
    · intro i hi
      have hh := (mem_filter.mp hi).1
      have hu := one_step W (hmin i hh) ((hg j hj).trans (hg i hh).symm) C
      have hv : bare W C i x ≤ 2^(j+d) :=
        (Nat.sub_le_iff_le_add.mpr hu).trans (toll_log C j)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hv
    intro i hi
    obtain ⟨hl,hr⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨le_of_not_gt hr,mem_range.mp (hs hl)⟩
  rw [← sum_filter_add_sum_filter_not S (fun i => i < j+d)]
  refine (add_le_add he ht).trans_eq ?_
  change (d:ℝ)*2+2 = ↑(2*d+2:ℕ)
  push_cast;ring

end Erdos749.Fault
