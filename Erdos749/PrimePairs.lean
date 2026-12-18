import Erdos749.PrimeSlots
import Mathlib.Combinatorics.Pigeonhole

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {Q n i j x y : ℕ}

/-!
Pigeonhole primes of one rank band into short intervals and split a
populous bin into the two disjoint pools required at that stage.
-/

lemma bin_estimate (h : 4096 ≤ Q) :
    (Q^6+1)*(2*Q^48) ≤ Q^59 := by
  have hp : 0 < Q := by omega
  calc
    _ ≤ (2*Q^6)*(2*Q^48) := Nat.mul_le_mul_right _ (by have := Nat.one_le_pow 6 Q hp; omega)
    _ = 4*Q^54 := by ring
    _ ≤ Q^5*Q^54 := Nat.mul_le_mul_right _ ((show 4 ≤ Q by omega).trans
      (Nat.le_self_pow (by decide : 5 ≠ 0) Q))
    _ = _ := by rw [← pow_add]

lemma populous_bin (h : 4096 ≤ Q) :
    ∃ B ⊆ slots Q, 2*Q^48 ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x/Q^58 = y/Q^58 := by
  have hp : 0 < Q := by omega
  have ht (x) (hx : x ∈ slots Q) : x/Q^58 ∈ range (Q^6+1) := by
    refine mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_div_right (slot_bounds h hx).2.2).trans ?_))
    rw [show Q^64 = Q^6*Q^58 by rw [← pow_add],Nat.mul_div_cancel _ (by positivity)]
  have he : (range (Q^6+1)).card*(2*Q^48) ≤ (slots Q).card :=
    by rw [card_range,card_slots]; exact bin_estimate h
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := fun x => x/Q^58) ht (nonempty_range_iff.mpr (by omega)) he
  exact ⟨_,filter_subset _ _,hi,fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

lemma close_primes (h : 4096 ≤ Q) (hx : x ∈ slots Q) (he : x/Q^58 = y/Q^58) :
    y*Q^2 ≤ x*(Q^2+1) := by
  have hp : 0 < Q := by omega
  have hh : y ≤ x+Q^58 := by
    have hu := Nat.mod_add_div x (Q^58)
    rw [he] at hu
    have hv := Nat.mod_add_div y (Q^58)
    have ht := Nat.mod_lt y (show 0 < Q^58 by positivity)
    linarith only [hu,hv,ht,Nat.zero_le (x%Q^58)]
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [add_mul,← pow_add,mul_add,mul_one]
  exact Nat.add_le_add_left (slot_bounds h hx).2.1 _

structure PairPools (Q : ℕ) (S T : Finset ℕ) : Prop where
  left : S ⊆ slots Q
  right : T ⊆ slots Q
  sizes : Q^48 ≤ S.card ∧ Q^48 ≤ T.card
  apart : Disjoint S T
  near : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, y*Q^2 ≤ x*(Q^2+1)

lemma pair_pools (h : 4096 ≤ Q) : ∃ S T : Finset ℕ, PairPools Q S T := by
  obtain ⟨B,hb,hc,he⟩ := populous_bin h
  obtain ⟨S,hs,hS⟩ := exists_subset_card_eq (show Q^48 ≤ B.card by omega)
  refine ⟨S,B \ S,hs.trans hb,sdiff_subset.trans hb,⟨hS.ge,?_⟩,disjoint_sdiff,?_⟩
  · rw [card_sdiff_of_subset hs]
    omega
  intro x hx y hy
  have hu : S ∪ (B \ S) ⊆ B := union_subset hs sdiff_subset
  exact close_primes h (hb (hu hx)) (he x (hu hx) y (hu hy))

end Erdos749.Cube
