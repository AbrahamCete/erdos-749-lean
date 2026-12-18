import Erdos749.CubeReuse

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

/-!
A quantitative obstruction to trying to make an independent
multiplicative cube critical. Under a sum cap, a nontrivial digit
uses definite mean distance from both ends of its allowed interval.
-/

def totalWeight (F : Finset ℕ) := ∑ x ∈ F, x

lemma basic_weight (h : 2 ≤ F.card) : F.card ≤ 2*totalWeight F := by
  have hh : (F.erase 0).card ≤ totalWeight F := by
    refine LE.le.trans ?_ (show ∑ x ∈ F.erase 0, x ≤ totalWeight F from
      sum_le_sum_of_subset (erase_subset _ _))
    simpa using sum_le_sum (s := F.erase 0) (f := fun _ => 1) (g := fun x => x)
      (fun x hx => Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hx).1)
  by_cases he : 0 ∈ F
  · have := card_erase_add_one he
    omega
  · rw [erase_eq_of_notMem he] at hh
    omega

def bottom (F : Finset ℕ) := F.filter fun x => F.card*x ≤ 2*totalWeight F

lemma bottom_size (h : 2 ≤ F.card) : F.card ≤ 2*(bottom F).card := by
  let G := F.filter fun x => ¬ F.card*x ≤ 2*totalWeight F
  have hh : (bottom F).card+G.card = F.card := card_filter_add_card_filter_not _
  have hu : G.card*(2*totalWeight F) ≤ F.card*totalWeight F := by
    rw [show G.card*(2*totalWeight F) = ∑ _ ∈ G, 2*totalWeight F by simp,
      totalWeight,mul_sum _ _ F.card]
    refine (sum_le_sum (s := G) (g := fun x => F.card*x) ?_).trans
      (sum_le_sum_of_subset (filter_subset _ _))
    intro x hx
    exact (le_of_not_ge (mem_filter.mp hx).2)
  have he : G.card*2 ≤ F.card := by
    rw [← mul_assoc] at hu
    exact Nat.le_of_mul_le_mul_right hu (by have := basic_weight h; omega)
  omega

lemma bottom_support (h : 2 ≤ F.card) :
    (support (bottom F)).card*F.card ≤ 6*totalWeight F := by
  have hp : 0 < F.card := by omega
  have hh : support (bottom F) ⊆ range (4*totalWeight F/F.card+1) := by
    intro n hn
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_support.mp hn
    refine mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr ?_))
    linarith only [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  have hu := Nat.mul_le_mul_right F.card ((card_le_card hh).trans_eq (card_range _))
  apply hu.trans
  rw [add_mul,one_mul]
  have := Nat.div_mul_le_self (4*totalWeight F) F.card
  have := basic_weight h
  omega

lemma weight_bound (h : 2 ≤ F.card) (hc : ∀ n, ways F F n ≤ C) :
    F.card^3 ≤ (24*C)*totalWeight F := by
  have hC : BoundedRep F C := fun n => by rw [← ways_eq]; exact_mod_cast hc n
  have he : (bottom F).card^2 ≤ (support (bottom F)).card*C :=
    by exact_mod_cast Width.Blocks.square_count (G := bottom F) (filter_subset _ _) hC
  calc
    _ = F.card^2*F.card := by ring
    _ ≤ (2*(bottom F).card)^2*F.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bottom_size h) 2)
    _ = 4*((bottom F).card^2*F.card) := by ring
    _ ≤ 4*((support (bottom F)).card*C*F.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
    _ = 4*C*((support (bottom F)).card*F.card) := by ring
    _ ≤ 4*C*(6*totalWeight F) := Nat.mul_le_mul_left _ (bottom_support h)
    _ = _ := by ring

end Erdos749.Multiplicative
