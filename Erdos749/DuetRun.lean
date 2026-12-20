import Erdos749.DuetPrune

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Plan
variable (a : Plan)

def first := a.kit.L (ambient a.D)
def state (N : ℕ) : State := ⟨a.first,N,a.g,fun _ _ => 0⟩

theorem finite_choice (N : ℕ) :
    ∃ (R : Row (ambient a.D)) (X : Book),
      Stock (a.state N) R X a.e a.D (a.width+4) 0 (2^a.m) := by
  have hp : 2^a.D ≤ ambient a.D := by have := (ambient_bounds a.D).2.1; omega
  obtain ⟨R,hr⟩ := a.kit.rows hp N
  have hL : a.start ≤ (a.state N).L := Nat.le_add_right _ _
  obtain ⟨σ,hσ⟩ := a.painting hp hL hr
  choose! X hX using fun k (hk : Period (a.state N) k) =>
    a.choose_words (hL.trans hk.1) (hσ k hk.1 hk.2)
  have ht (k : ℕ) (hk : Period (a.state N) k) : (X k).card ≤ 2^(a.e*k) := by
    apply (card_le_card (hX _ hk).sub).trans
    rw [a.kit.supply (hL.trans hk.1)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine ⟨R,X,?_,fun k hk => (hX k hk).many,ht,?_,?_,?_⟩
  · exact fun k hk v hv => a.code.small univ k v ((hX _ hk).sub hv)
  · intro k hk x hx
    have hu : X k ×ˢ X k ⊆ a.kit.whole k k :=
      product_subset_product (hX _ hk).sub (hX _ hk).sub
    exact (card_le_card (filter_subset_filter _ hu)).trans (a.kit.diagonal (R := R) (hu hx))
  · intro k l hl x hx
    exact a.mixed hL (mem_Ico.mpr ⟨hl.1,hl.2.1⟩) (hX _ hl.left) (hX _ hl.right) hx
  · intro k l h _ _
    simpa [Cascade.mass,Cascade.weight,power,state] using ht k h.left

/-- The simultaneous two-ended colouring works at all sufficiently large prefixes
of one infinite set. -/
theorem growth :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*a.g) ∧
      ∀ α : ℝ, α*((a.D+4:ℕ):ℝ) < a.net →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  apply geometric_growth (L := a.first) (by omega) a.net_pos
  intro N
  obtain ⟨R,X,hX⟩ := a.finite_choice N
  refine ⟨seq (a.state N) R X, cap hX a.orders,?_⟩
  intro k hk hk'
  simpa only [net,radixFor,← pow_mul] using prefix_size hX (k := k) ⟨hk,hk'⟩

end Plan

end Erdos749.Duet
