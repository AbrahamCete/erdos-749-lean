import Erdos749.QuintPenalty

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! Truncate the inclusion kernel above ten. Its signed Boolean law is
then supported on sets of size at most ten, all globally cap eight.
No constraint of any degree on the forbidden part of the cube remains. -/

variable {X Y S T A : V} {n i : ℕ} (a : Coin)

def adjusted (X : V) := coeff X + fine X

def closed (a : Coin) (X : V) :=
  if X.card ≤ 10 then wt a X * ∑ T ∈ X.powerset, adjusted T else 0

lemma revise (hx : X.card ≤ 10) :
    closed a X = kernel a X + wt a X * fine X := by
  rw [closed,ite_eq_left hx,kernel,← mul_add]
  simp only [adjusted,sum_add_distrib]
  rw [sum_eq_single_of_mem X (f := fine) (mem_powerset.mpr (subset_refl _))]
  intro T ht hn
  have hu := mem_powerset.mp ht
  exact fine_small ((card_lt_card ⟨hu,fun h => hn (Subset.antisymm hu h)⟩).trans_le hx)

lemma unchanged (hx : X.card ≤ 9) : closed a X = kernel a X := by
  rw [revise a (by omega : X.card ≤ 10),fine_small (by omega : X.card < 10),mul_zero,add_zero]

lemma cancel_ten (hx : X.card = 10) (h : ∃ i ∈ X, Mirror (X.erase i)) :
    closed a X = 0 := by
  rw [revise a hx.le,kernel,fine,ite_eq_left ⟨hx,h⟩]
  ring

lemma ban (h : Mirror T) (ht : 9 ≤ T.card) (hu : T ⊆ X) :
    closed a X = 0 := by
  by_cases hx : X.card ≤ 10
  · have hh := card_le_card hu
    rcases eq_or_ne T X with e|ne
    · subst T
      rw [revise a hx,forbidden a h (show X.card = 9 ∨ X.card = 10 by omega)]
      by_cases hg : fine X = 0
      · rw [hg,mul_zero,add_zero]
      obtain ⟨hc,i,hi,hu,_⟩ := fine_cases hg
      have hf := cancel_ten a hc ⟨i,hi,hu⟩
      rwa [revise a hx,forbidden a h (.inr hc)] at hf
    obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬X ⊆ T from fun g => ne (Subset.antisymm hu g))
    have he : T ⊆ X.erase i :=
      fun _ h' => mem_erase.mpr ⟨fun q => hn (q ▸ h'),hu h'⟩
    have hc := card_le_card he
    rw [card_erase_of_mem hi] at hc
    have hg : X.erase i = T := (eq_of_subset_of_card_le he
      (by rw [card_erase_of_mem hi];omega)).symm
    exact cancel_ten a (by omega : X.card = 10) ⟨i,hi,hg ▸ h⟩
  rw [closed,ite_eq_right hx]

lemma offense (h : 8 < sumRep (↑X : Set ℕ) n) :
    ∃ T ⊆ X, Mirror T ∧ 9 ≤ T.card := by
  let T := (range (n+1)).filter fun i => i ∈ X ∧ n-i ∈ X
  have hh : sumRep (↑X : Set ℕ) n = T.card := by
    rw [sumRep_def,card_filter,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [T]
  refine ⟨T,fun _ hi => (mem_filter.mp hi).2.1,⟨n,?_⟩,hh ▸ h⟩
  intro i hi
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
  have he := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact ⟨he,mem_filter.mpr ⟨mem_range.mpr (by omega),h₂,by rwa [Nat.sub_sub_self he]⟩⟩

def Safe (X : V) := X.card ≤ 10 ∧ ∀ n, sumRep (↑X : Set ℕ) n ≤ 8

lemma supported (h : Marked.invert S (closed a) X ≠ 0) : Safe X := by
  obtain ⟨T,ht,hg⟩ := exists_ne_zero_of_sum_ne_zero h
  have hs : X ⊆ T := (mem_filter.mp ht).2
  have he := right_ne_zero_of_mul hg
  constructor
  · apply (card_le_card hs).trans
    by_contra hn
    exact he (ite_eq_right hn)
  intro n
  by_contra! hn
  obtain ⟨U,hu,h₁,h₂⟩ := offense hn
  exact he (ban a h₁ h₂ (hu.trans hs))

end Erdos749.Moment.Quint
