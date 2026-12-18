import Erdos749.ProductPowers

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

/-!
Use (4ab)^q ≤ (a+b)^(2q) on every ordered pair. Treat the last
fiber separately: neither its mass nor its cardinality is multiplied
by the representation cap.
-/

theorem power_square (hu : ∀ x ∈ F, x ≤ H)
    (hc : ∀ n, ways F F n ≤ C) (q : ℕ) :
    4^q * (power F q)^2 ≤ (2*H)^(2*q) + C * ∑ n ∈ range (2*H), n^(2*q) := by
  have he : ∀ p ∈ F ×ˢ F, total p ∈ range (2*H+1) := by
    intro p hp
    have := hu _ (mem_product.mp hp).1
    have := hu _ (mem_product.mp hp).2
    exact mem_range.mpr (by unfold total; omega)
  have ht : ways F F (2*H) ≤ 1 := by
    apply card_le_one.mpr
    intro p hp r hr
    have h (x : Pair) (hx : x ∈ solutions F F (2*H)) : x = (H,H) := by
      obtain ⟨⟨ha,hb⟩,hh⟩ := mem_solutions.mp hx
      have := hu _ ha
      have := hu _ hb
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    exact (h p hp).trans (h r hr).symm
  have hpair (a b : ℕ) : 4^q*(a^q*b^q) ≤ (a+b)^(2*q) := by
    rw [← mul_pow,← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [sq_nonneg ((a:ℤ)-b)]) _
  calc
    _ ≤ ∑ p ∈ F ×ˢ F, total p ^ (2*q) := by
      rw [power,sq,sum_mul_sum,sum_product,mul_sum]
      apply sum_le_sum
      intro a _
      rw [mul_sum]
      exact sum_le_sum fun b _ => hpair a b
    _ = ∑ n ∈ range (2*H+1), ways F F n*n^(2*q) := by
      rw [← sum_fiberwise_of_maps_to he]
      apply sum_congr rfl
      intro n _
      refine (sum_congr rfl (g := fun _ => n^(2*q))
        (fun p hp => by rw [(mem_filter.mp hp).2])).trans ?_
      rw [sum_const,smul_eq_mul]; rfl
    _ ≤ _ := by
      rw [sum_range_succ,add_comm,mul_sum]
      exact Nat.add_le_add ((Nat.mul_le_mul_right _ ht).trans_eq (one_mul _))
        (sum_le_sum fun n _ => Nat.mul_le_mul_right _ (hc n))

end Erdos749.Multiplicative
