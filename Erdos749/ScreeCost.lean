import Erdos749.ScreeReserve

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {I : Finset ℕ}

lemma tests (hf : F.Nonempty) (hs : 2^n ≤ 2^b*F.card) (hi : i ≤ n)
    (h : ¬ Free F n 2 d i) : 1 ≤ (2:ℝ)^(b+d)*yield F i := by
  have he : labels F i ≤ 2^(n-i+d) := le_of_not_gt (mt free_iff.mpr h)
  have hh : labels F i * 2^i ≤ 2^(b+d)*F.card := by
    refine (Nat.mul_le_mul_right _ he).trans ?_
    rw [← pow_add,show n-i+d+i=d+n by omega,pow_add,add_comm b,pow_add _ d b,mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  have hp : (0:ℝ) < labels F i := by exact_mod_cast labels_pos hf i
  rw [yield,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hh

lemma tails (hI : ∀ i ∈ I, a ≤ i) :
    ∑ i ∈ I, (2:ℝ)^a/2^i ≤ 2 := by
  let m := a+1+I.sup id
  have hs : I ⊆ Ico a m := by
    intro i hi
    have hh : i ≤ I.sup id := le_sup (f:=id) hi
    exact mem_Ico.mpr ⟨hI i hi,by unfold m;omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)).trans ?_
  rw [sum_Ico_eq_sum_range]
  have he (j) (_ : j ∈ range (m-a)) :
      (2:ℝ)^a/2^(a+j) = ((2:ℝ)/2^j - 2/2^(j+1)) := by
    rw [pow_add,pow_succ];field_simp;ring
  rw [sum_congr rfl he, sum_range_sub' (fun k => (2:ℝ)/2^k),pow_zero,div_one]
  exact sub_le_self _ (by positivity)

lemma climb (hI : ∀ i ∈ I, i ≤ a) :
    ∑ i ∈ I, (2:ℝ)^i/2^a ≤ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg (show I ⊆ range (a+1) from
    fun i hi => mem_range.mpr (Nat.lt_succ_iff.mpr (hI i hi))) (fun _ _ _ => by positivity)).trans ?_
  have he (j) (_ : j ∈ range (a+1)) :
      (2:ℝ)^j/2^a = (2^(j+1)/2^a - 2^j/2^a) := by rw [pow_succ];ring
  rw [sum_congr rfl he, sum_range_sub (fun k => (2:ℝ)^k / 2^a),pow_succ]
  refine (sub_le_self _ (by positivity)).trans_eq ?_
  field_simp

lemma floor_cost {x t b : ℝ} (hb : 0 ≤ b) (h : 1 ≤ b*x) :
    1 ≤ b^2 * (max 0 (x-t))^2 + 2*(b*t) := by
  have he := mul_le_mul_of_nonneg_left (le_max_right 0 (x-t)) hb
  linarith only [sq_nonneg (b*max 0 (x-t)-1),h,he]

lemma bound_fees (hs : 2^n ≤ 2^b*F.card) (hl : ∀ i ∈ I, b+d ≤ i)
    (hu : ∀ i ∈ I, i+2*b+d ≤ n) :
    ∑ i ∈ I, (2:ℝ)^(b+d)*fee F i ≤ 6 := by
  have hh : (2:ℝ)^(n-(2*b+d)) ≤ F.card / (2:ℝ)^(b+d) ∨ I = ∅ := by
    rcases I.eq_empty_or_nonempty with h|⟨j,hj⟩
    · exact .inr h
    · have h' := hu _ hj
      left
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← pow_add,show n-(2*b+d)+(b+d)=n-b by omega]
      exact_mod_cast (show 2^(n-b) ≤ F.card from
        Nat.le_of_mul_le_mul_left (by rwa [← pow_add,Nat.add_sub_of_le (by omega)])
          (show 0 < 2^b by positivity))
  rcases hh with hh|rfl
  · have hh' := (le_div_iff₀ (by positivity)).mp hh
    have hp : (0:ℝ) < F.card := lt_of_lt_of_le (by positivity) hh'
    have hc : ∑ i ∈ I, (2:ℝ)^(b+d)*fee F i ≤
        ∑ i ∈ I, (2:ℝ)^(b+d)/2^i + 2 * ∑ i ∈ I, (2:ℝ)^i/2^(n-(2*b+d)) := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      unfold fee
      rw [mul_add,mul_one_div]
      apply add_le_add_right
      field_simp
      linarith
    linarith only [hc,tails hl,climb (a:=n-(2*b+d)) (I:=I)
      (fun i hi => by have := hu i hi;omega)]
  · simp

end Erdos749.Scree
