import Erdos749.MosaicTotal

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! The disjoint union and the at most one common vertex can be
handled by the same centred product rule as in Quint. For unions
of size nine or ten only the coefficient of the entire union can
need a premium. -/

open Quint
variable {X Y S T A B : V} {n i j m R : ℕ} {a : Coin} {δ ε : ℝ} {D : Finset V}

def matrix (a : Coin) (R : ℕ) (S X Y : V) := E a R S (wick a X * wick a Y)

lemma row (a : Coin) (hx : X ⊆ S) (hy : Y ⊆ S) (hc : (X ∪ Y).card ≤ R) :
    matrix a R S X Y = wt a (X ∪ Y) *
      ∑ J ∈ (shared X Y).powerset, bargain a (shared X Y) J * signed ((X ∪ Y) \ J) := by
  rw [matrix,wick_mul,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have h₁ : (X ∪ Y) \ J ⊆ S := sdiff_subset.trans (union_subset hx hy)
  have h₂ : wt a ((X ∪ Y) \ J) * wt a J = wt a (X ∪ Y) :=
    prod_sdiff ((mem_powerset.mp hJ).trans (shared_sub X Y))
  rw [map_smul,smul_eq_mul,centre a h₁ ((card_le_card sdiff_subset).trans hc),← h₂]
  ring

lemma row_self (a : Coin) (hr : 10 ≤ R) (hx : X ⊆ S) (hc : X.card ≤ 5) :
    matrix a R S X X = variance a X := by
  rw [← Quint.diagonal a hx hc,Quint.cross_wick a hx hx (by rw [union_self];omega),
    row a hx hx (by rw [union_self];omega),union_self]
  refine congrArg (wt a X * ·) (sum_congr rfl fun J _ => ?_)
  have hg : (X \ J).card ≤ 5 := (card_le_card sdiff_subset).trans hc
  rw [signed_small (by omega : (X \ J).card ≤ 8),adjusted,fine_small (by omega),add_zero]

lemma row_distinct (a : Coin) (hr : 10 ≤ R) (hx : X ∈ five S) (hy : Y ∈ five S)
    (hne : X ≠ Y) :
    matrix a R S X Y = wt a (X ∪ Y) *
      ((∑ J ∈ (shared X Y).powerset, bargain a (shared X Y) J * bump ((X ∪ Y) \ J)) +
        bargain a (shared X Y) ∅ * premium (X ∪ Y)) := by
  obtain ⟨h₁,h₂⟩ := mem_five.mp hx
  obtain ⟨h₃,h₄⟩ := mem_five.mp hy
  have hc : (X ∪ Y).card ≤ R := (card_union_le X Y).trans (by omega)
  rw [row a h₁ h₃ hc]
  congr 1
  have he : (∑ J ∈ (shared X Y).powerset, bargain a (shared X Y) J * premium ((X ∪ Y) \ J)) =
      bargain a (shared X Y) ∅ * premium (X ∪ Y) := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp
    intro J hJ hn
    have hh := (mem_powerset.mp hJ).trans (shared_sub X Y)
    have hg : ((X ∪ Y) \ J).card ≤ 8 := by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      have := card_le_card (mem_powerset.mp hJ)
      have := card_union_add_card_inter X Y
      rw [card_sdiff_of_subset hh]; unfold shared at *;omega
    rw [premium,signed_small hg,sub_self,mul_zero]
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have hg : (X ∪ Y) \ J ≠ ∅ := by
    intro g
    have hf := (sdiff_eq_empty_iff_subset.mp g).trans (mem_powerset.mp hJ)
    exact hne (Subset.antisymm (fun _ hx => (mem_inter.mp (hf (mem_union_left _ hx))).2)
      (fun _ hy => (mem_inter.mp (hf (mem_union_right _ hy))).1))
  rw [premium,Quint.coeff,ite_eq_right hg,zero_add]
  ring

lemma row_bound (h : Control a δ ε) (hr : 10 ≤ R) (hx : X ∈ five S)
    (hy : Y ∈ five S) (hne : X ≠ Y) :
    |matrix a R S X Y| * Quint.charge δ Y ≤
      wt a X * (bills a δ X Y + Quint.pay a δ X Y * |premium (X ∪ Y)|) := by
  rw [row_distinct a hr hx hy hne,abs_mul,abs_of_nonneg (wt_pos a _),wt_tail,
    mul_right_comm _ _ (Quint.charge δ Y),mul_assoc (wt a X),mul_assoc (wt a X)]
  apply mul_le_mul_of_nonneg_left _ (wt_pos a X)
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Quint.pay_pos h X Y)).trans
  rw [mul_add]
  apply add_le_add (Quint.balance h (mem_five.mp hx).2 (mem_five.mp hy).2)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (bargain_bound _ _ _))
    (Quint.pay_pos h X Y)

end Erdos749.Moment.Mosaic
