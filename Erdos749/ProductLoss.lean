import Erdos749.ProductTensor

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

variable {I : Type} [Fintype I] {D : I → Finset ℕ}

/-!
Strict exponential loss under the full Cartesian product construction,
without hypotheses on uniqueness of factorization or relative spreads.
-/

/-- If all allowed products have bounded ordered sum multiplicity, the
squared size divided by the product of digit maxima decays exponentially
in the number of nonsingleton digits. -/
theorem product_loss [Nonempty I] {u : I → ℕ}
    (hd : ∀ i, 2 ≤ (D i).card) (hp : ∀ i, ∀ x ∈ D i, 0 < x)
    (hu : ∀ i, ∀ x ∈ D i, x ≤ u i)
    (hc : ∀ n, ways (box D) (box D) n ≤ C) :
    4^Fintype.card I*((box D).card^2)^(8*C+1) ≤
      3^Fintype.card I*(24*C)^(8*C)*(∏ i, u i)^(8*C+1) := by
  refine tensor_loss (D := D) (Subset.refl _) ?_ hu ?_ ?_ hc
  · intro i
    by_contra! h
    have hh : (D i).card ≤ 1 := card_le_one.mpr (by
      intro a ha b hb
      have := hp i a ha
      have := hp i b hb
      have := hu i a ha
      have := hu i b hb
      omega)
    have := hd i
    omega
  · intro i
    obtain ⟨m,hm,hh⟩ := digit_copy hd hp i
    exact inherit_cap hm hh hc
  · let i := Classical.arbitrary I
    obtain ⟨m,hm,hh⟩ := digit_copy hd hp i
    refine (hd i).trans (card_le_card_of_injOn (· * m) (fun x hx => hh x hx) ?_)
    exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hm he

end Erdos749.Multiplicative
