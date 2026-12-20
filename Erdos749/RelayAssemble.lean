import Erdos749.RelayMixed
import Erdos749.CascadeCompact

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

open Filter

namespace Plan
variable (a : Plan)

def L := a.beginAt (ambient a.D)
def state (N : ℕ) : State := ⟨a.L,N,a.g,fun _ _ => 0⟩
lemma first : a.start ≤ a.L := Nat.le_add_right _ _

theorem finite_choice (N : ℕ) :
    ∃ (R : Row (ambient a.D)) (X : Book),
      Stock (a.state N) R X a.e a.D (b+4) 0 (2^a.m) := by
  have hp : 2^a.D ≤ ambient a.D := by have := (ambient_bounds a.D).2.1; omega
  obtain ⟨R,hr⟩ := a.choose_rows hp N
  have he : ∀ k, ∃ t, Period (a.state N) k → a.Fits R a.L k t := by
    intro k
    by_cases h : Period (a.state N) k
    · obtain ⟨t,ht⟩ := a.select a.L a.first h.1 (hr k h.1 h.2)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun hf => (h hf).elim⟩
  choose τ hτ using he
  let X := a.book R a.L τ
  have ht (k : ℕ) (hk : Period (a.state N) k) : (X k).card ≤ 2^(a.e*k) := by
    unfold X
    rw [book_size]
    apply (card_le_card sdiff_subset).trans
    rw [a.core.labels_size (a.first.trans hk.1)]
    exact Nat.pow_le_pow_right (by decide) (a.size_le _ _)
  refine ⟨R,X,fun k hk => a.thin_book (hτ k hk),?_,ht,?_,?_,?_⟩
  · intro k hk
    unfold X
    rw [book_size]
    exact a.keep_size (a.first.trans hk.1) (hτ k hk) (hr k hk.1 hk.2)
  · intro k hk x hx
    obtain ⟨x,hx₁,rfl⟩ := a.in_deck hx
    exact (a.card_ink x).trans (a.diagonal (hτ k hk) hx₁)
  · intro k l hl x hx
    obtain ⟨x,hx₁,rfl⟩ := a.in_deck hx
    exact (a.card_ink x).trans (a.mixed (mem_Ico.mpr ⟨hl.1,hl.2.1⟩)
      (hτ k hl.left) (hτ l hl.right) hx₁)
  · intro k l h _ _
    simpa [Cascade.mass,Cascade.weight,power,state] using ht k h.left

/-- An entire infinite set, not just good finite truncations or one good scale. -/
theorem growth :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*a.g) ∧
      ∀ α : ℝ, α*((a.D+4:ℕ):ℝ) < a.net →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  apply geometric_growth (L := a.L) (by omega) a.rate_room.1
  intro N
  obtain ⟨R,X,hX⟩ := a.finite_choice N
  refine ⟨seq (a.state N) R X, cap hX a.orders,?_⟩
  intro k hk hk'
  simpa only [net,radixFor,← pow_mul] using prefix_size hX (k := k) ⟨hk,hk'⟩

end Plan

end Erdos749.Relay
