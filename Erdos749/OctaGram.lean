import Erdos749.OctaKernel

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! Orthogonal expansion of the unperturbed product Gram matrix.
The degree-four diagonal will pay for the perturbation. -/

variable {S X Y U : V}

def variance (a : Coin) (U : V) := wt a U * blank a U

lemma variance_pos (a : Coin) (U) : 0 ≤ variance a U :=
  mul_nonneg (wt_pos a _) (prod_nonneg fun _ _ => sub_nonneg.mpr (a.bound _))

def base (a : Coin) (X : V) (i : ℕ) := if i ∈ X then a.p i else 1
def bit (X : V) (i : ℕ) : ℝ := if i ∈ X then 1 else 0

def coord (a : Coin) (S X U : V) :=
  (∏ i ∈ U, bit X i) * ∏ i ∈ S \ U, base a X i

lemma one_bit (a : Coin) (X Y : V) (i : ℕ) :
    base a (X ∪ Y) i = a.p i*(1-a.p i) * bit X i * bit Y i + base a X i * base a Y i := by
  simp only [base,bit,mem_union]
  split_ifs <;> first | ring1 | tauto

lemma gram (a : Coin) (hX : X ⊆ S) (hY : Y ⊆ S) :
    wt a (X ∪ Y) =
      ∑ U ∈ S.powerset, variance a U * coord a S X U * coord a S Y U := by
  have he : wt a (X ∪ Y) = ∏ i ∈ S, base a (X ∪ Y) i := by
    unfold base wt
    rw [prod_ite_mem,inter_eq_right.mpr (union_subset hX hY)]
  rw [he]
  simp_rw [one_bit]
  rw [prod_add]
  refine sum_congr rfl fun U _ => ?_
  simp only [prod_mul_distrib,variance,coord,wt,blank]
  ring

lemma coord_top (a : Coin) (hU : U.card = 4) (hx : X.card ≤ 4) :
    coord a S X U = if U = X then 1 else 0 := by
  by_cases hh : U ⊆ X
  · have he : U = X := eq_of_subset_of_card_le hh (by omega)
    subst X
    have hu : ∏ i ∈ U, bit U i = 1 :=
      prod_eq_one fun _ hi => by simp [bit,hi]
    have hs : ∏ i ∈ S \ U, base a U i = 1 :=
      prod_eq_one fun _ hi => by simp [base,(mem_sdiff.mp hi).2]
    simp [coord,hu,hs]
  · obtain ⟨i,hi,hn⟩ := not_subset.mp hh
    rw [coord,prod_eq_zero hi (by simp [bit,hn]),zero_mul,ite_eq_right
      (show U ≠ X from fun h => hn (h ▸ hi))]

def quad (S : V) (c : M) (K : V → V → ℝ) :=
  ∑ X ∈ four S, ∑ Y ∈ four S, c X * c Y * K X Y

lemma gram_form (a : Coin) (S : V) (c : M) :
    quad S c (fun X Y => wt a (X ∪ Y)) =
      ∑ U ∈ S.powerset, variance a U * (∑ X ∈ four S, c X * coord a S X U)^2 := by
  calc
    _ = ∑ X ∈ four S, ∑ Y ∈ four S, ∑ U ∈ S.powerset,
        c X * c Y * (variance a U * coord a S X U * coord a S Y U) := by
      refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
      rw [← Finset.mul_sum,← gram a (in_four.mp hx).1 (in_four.mp hy).1]
    _ = _ := by
      simp_rw [sum_comm (s := four S) (t := S.powerset)]
      refine sum_congr rfl fun U _ => ?_
      rw [sq,Finset.sum_mul,Finset.mul_sum]
      refine sum_congr rfl fun X _ => ?_
      rw [Finset.mul_sum,Finset.mul_sum]
      exact sum_congr rfl fun Y _ => by ring

lemma gram_lower (a : Coin) (S : V) (c : M) :
    (∑ X ∈ four S, if X.card = 4 then variance a X * c X ^ 2 else 0) ≤
      quad S c (fun X Y => wt a (X ∪ Y)) := by
  rw [gram_form]
  apply sum_le_sum_of_subset_of_nonneg (show four S ⊆ S.powerset from filter_subset _ _)
    (fun U _ _ => mul_nonneg (variance_pos _ _) (sq_nonneg _)) |>.trans'
  refine sum_le_sum fun U hu => ?_
  split_ifs with hc
  · have he : (∑ X ∈ four S, c X * coord a S X U) = c U := by
      rw [sum_eq_single_of_mem U hu]
      · simp [coord_top a hc (in_four.mp hu).2]
      · intro X hx hn
        rw [coord_top a hc (in_four.mp hx).2,ite_eq_right (Ne.symm hn),mul_zero]
    rw [he]
  · exact mul_nonneg (variance_pos _ _) (sq_nonneg _)

end Erdos749.Moment.Octa
