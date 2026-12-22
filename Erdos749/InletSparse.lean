import Erdos749.InletCredit

/-! O(n^(1/1002)) exceptional dyadic shells up to 2^n, for both
the density and the size of the allowed exceptional proportion. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

lemma costs (hw : Window (epoch s) s) (h : lit A s (epoch s)) :
    #(eclipses A (nextAt s)) ≤ #(eclipses A s) + 129*amp (epoch s) := by
  let e := epoch s
  have hh : eclipses A (nextAt s) ⊆
      eclipses A s ∪ (Ico s (s+amp e) ∪ Ico (s+span e) (nextAt s)) := by
    intro x hx
    obtain ⟨hl,hd⟩ := eclipsed.mp hx
    rw [mem_union,eclipsed,mem_union,mem_Ico,mem_Ico]
    rcases lt_or_ge x s with h₁|h₁
    · exact Or.inl ⟨h₁,hd⟩
    rcases lt_or_ge x (s+amp e) with h₂|h₂
    · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
    exact Or.inr (Or.inr ⟨le_of_not_gt fun h₃ => radiant hw h h₂ h₃ hd,hl⟩)
  apply (card_le_card hh).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply (card_union_le ..).trans
  rw [Nat.card_Ico,Nat.card_Ico]
  unfold nextAt e rest
  omega

variable (h : Run S Z)

include h
lemma Run.reckon (i : ℕ) :
    #(eclipses (stream Z) (S i)) ≤ S 0 + credit (S i) := by
  induction i with
  | zero =>
    have hh : eclipses (stream Z) (S 0) ⊆ range (S 0) := filter_subset ..
    exact (card_le_card hh).trans ((card_range _).le.trans (Nat.le_add_right ..))
  | succ i ih =>
    rw [h.next i]
    exact (costs (h.live i) (h.near i)).trans ((Nat.add_le_add_right ih _).trans
      (by rw [add_assoc]; exact Nat.add_le_add_left (earns (h.live i)) _))

lemma Run.segment (hn : S 0 ≤ n) : ∃ i, S i ≤ n ∧ n < S (i+1) := by
  have he : ∃ i, n < S (i+1) := ⟨n,h.ordered.id_le (n+1)⟩
  let i := Nat.find he
  refine ⟨i,?_,Nat.find_spec he⟩
  rcases hi : i with _|j
  · exact hn
  · exact not_lt.mp (Nat.find_min he (show j < i by omega))

lemma Run.tally (hn : S 0 ≤ n) :
    #(eclipses (stream Z) n) ≤ S 0 + 2^1046*amp (epoch n) := by
  obtain ⟨i,hl,hu⟩ := h.segment hn
  have hh : eclipses (stream Z) n ⊆ eclipses (stream Z) (S (i+1)) :=
    fun _ hx => eclipsed.mpr ⟨(eclipsed.mp hx).1.trans hu,(eclipsed.mp hx).2⟩
  refine ((card_le_card hh).trans (h.reckon (i+1))).trans (Nat.add_le_add_left ?_ _)
  have he : epoch (S (i+1)) ≤ epoch n + 1 := by
    rw [h.next]
    exact (increment (h.live i)).trans (Nat.add_le_add_right (epoch_mono hl) 1)
  have ha : amp (epoch (S (i+1))) ≤ 2*amp (epoch n) := by
    unfold amp
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) he
  refine (Nat.mul_le_mul_left 1024 (reserve_upper (h.live _))).trans ?_
  refine (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left _ ha)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Erdos749.Inlet
