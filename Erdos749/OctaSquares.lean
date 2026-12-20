import Erdos749.OctaRows

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! The signed functional is positive on squares. Both the unmodified
degree-four product Gram and the perturbation have explicit bounds. -/

variable {a : Coin} {n N : ℕ} {S : V}

def poly (S : V) (c : M) := ∑ X ∈ four S, c X • Marked.test X

lemma square_eq (a : Coin) (S : V) (c : M) :
    E a S (poly S c ^ 2) = quad S c (fun X Y => kernel a (X ∪ Y)) := by
  rw [sq,poly,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [Finset.mul_sum,map_sum]
  refine sum_congr rfl fun Y hy => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,read_mul a
    (in_four.mp hx).1 (in_four.mp hy).1]
  simp [mul_assoc]

lemma split_form (a : Coin) (S : V) (c : M) :
    quad S c (fun X Y => kernel a (X ∪ Y)) =
      quad S c (fun X Y => wt a (X ∪ Y)) - quad S c (edge a) := by
  unfold quad
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun X hx => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun Y hy => ?_
  simp only [kernel_union a hx hy,mul_sub]

lemma edge_form (a : Coin) (S : V) (c : M) :
    quad S c (edge a) ≤ ∑ X ∈ four S, c X ^ 2 * ∑ Y ∈ four S, edge a X Y := by
  have he :
      (∑ X ∈ four S, ∑ Y ∈ four S, c Y ^ 2 * edge a X Y) =
      (∑ X ∈ four S, ∑ Y ∈ four S, c X ^ 2 * edge a X Y) := by
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by rw [edge_symm]
  have hh :
      (∑ X ∈ four S, ∑ Y ∈ four S, 2 * (c X * c Y * edge a X Y)) ≤
      ∑ X ∈ four S, ∑ Y ∈ four S, (c X ^ 2 * edge a X Y + c Y ^ 2 * edge a X Y) := by
    refine sum_le_sum fun X _ => sum_le_sum fun Y _ => ?_
    linarith only [mul_nonneg (sq_nonneg (c X-c Y)) (edge_pos a X Y)]
  simp only [← Finset.mul_sum,sum_add_distrib] at hh
  simp only [← Finset.mul_sum] at he
  rw [he] at hh
  unfold quad
  linarith only [hh]

theorem Priced.positive (h : Priced a S) (c : M) : 0 ≤ E a S (poly S c ^ 2) := by
  rw [square_eq,split_form,sub_nonneg]
  refine (edge_form _ _ _).trans (le_trans ?_ (gram_lower _ _ _))
  refine sum_le_sum fun X hx => ?_
  refine (mul_le_mul_of_nonneg_left (h X hx) (sq_nonneg _)).trans ?_
  split_ifs <;> simp [mul_comm]

lemma Priced.square (h : Priced a (range N)) {f : M} (hf : Exposure.Polynomial 4 N f) :
    0 ≤ E a (range N) (f ^ 2) := by
  obtain ⟨c,hc⟩ := hf
  suffices hh : E a (range N) (f ^ 2) = E a (range N) (poly (range N) c ^ 2) by
    rw [hh]
    exact h.positive _
  apply cong
  intro F hF
  simp only [Pi.pow_apply,hc F hF,poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end Erdos749.Moment.Octa
