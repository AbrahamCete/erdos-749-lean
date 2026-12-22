import Erdos749.ScreeRect

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

/-! The Gram matrix of dyadic indicator tests is bounded by the
Toeplitz kernel 2^(-|i-j|), without any containment assumptions. -/

def curve (i j : ℕ) : ℝ := ((2:ℝ)^(min i j))^2 / (2^i * 2^j)

lemma curve_flip (i j : ℕ) : curve i j = curve j i := by
  rw [curve,curve,min_comm,mul_comm]

lemma curve_nn (i j : ℕ) : 0 ≤ curve i j := by unfold curve; positivity

lemma curve_left (h : i ≤ j) : curve i j = (2:ℝ)^i / 2^j := by
  rw [curve,min_eq_left h];field_simp

lemma curve_sum (i : ℕ) (I : Finset ℕ) : ∑ j ∈ I, curve i j ≤ 3 := by
  let m := i+1+I.sup id
  have hm : i ≤ m := by unfold m;omega
  have hs : I ⊆ range m := by
    intro j hj
    have hh : j ≤ I.sup id := le_sup (f:=id) hj
    rw [mem_range];unfold m;omega
  refine (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => curve_nn _ _)).trans ?_
  rw [← sum_range_add_sum_Ico _ hm,sum_Ico_eq_sum_range]
  have low : ∑ j ∈ range i, curve i j ≤ 1 := by
    have he (j) (hj : j ∈ range i) :
        curve i j = ((2:ℝ)^(j+1) / 2^i - 2^j / 2^i) := by
      rw [curve_flip,curve_left (mem_range.mp hj).le,pow_succ];ring
    rw [sum_congr rfl he, sum_range_sub (fun k => (2:ℝ)^k / 2^i),div_self (by positivity)]
    exact sub_le_self _ (by positivity)
  have high : ∑ j ∈ range (m-i), curve i (i+j) ≤ 2 := by
    have he (j) (_ : j ∈ range (m-i)) :
        curve i (i+j) = ((2:ℝ)/2^j - 2/2^(j+1)) := by
      rw [curve_left (Nat.le_add_right ..),pow_add,pow_succ];field_simp;ring
    rw [sum_congr rfl he, sum_range_sub' (fun k => (2:ℝ)/2^k),pow_zero,div_one]
    exact sub_le_self _ (by positivity)
  linarith

lemma curve_cost (I : Finset ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, (a i)*(a j)*curve i j ≤ 3 * ∑ i ∈ I, (a i)^2 := by
  have hh : ∑ i ∈ I, ∑ j ∈ I, (a i)^2*curve i j ≤ 3* ∑ i ∈ I, (a i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum,mul_comm 3]
    exact mul_le_mul_of_nonneg_left (curve_sum ..) (sq_nonneg _)
  have he : (∑ i ∈ I, ∑ j ∈ I, (a j)^2*curve i j) =
      ∑ i ∈ I, ∑ j ∈ I, (a i)^2*curve i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [curve_flip i]
  have hx : 2 * (∑ i ∈ I, ∑ j ∈ I, (a i)*(a j)*curve i j) ≤
      (∑ i ∈ I, ∑ j ∈ I, (a i)^2*curve i j) + ∑ i ∈ I, ∑ j ∈ I, (a j)^2*curve i j := by
    simp only [← sum_add_distrib,mul_sum]
    apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (sq_nonneg (a i-a j)) (curve_nn i j)]
  linarith

end Erdos749.Scree
