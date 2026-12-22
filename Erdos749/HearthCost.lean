import Erdos749.HearthReserve

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
/-! Deterministic conditional expectations, over a different candidate
list at each target. All budgets and all potentials are integers. -/

def pot (W : Finset ℕ) (z : ℕ) (F : Finset ℕ) (R : Set ℕ) :=
  ∑ u ∈ W, z ^ score F R u

lemma light (ht : t ∈ R) (hz : 1 ≤ z) (hV : ∀ x ∈ V, x ≤ t) (u : ℕ) (F : Finset ℕ) :
    ∑ x ∈ clear V F t, z ^ score (plant F t x) (R \ {t}) u ≤
      ((clear V F t).card + 2*(F.card+1)*z) * z ^ score F R u := by
  let f (x : ℕ) := if contact F t x u then 1 else 0
  have ha : ∑ x ∈ clear V F t, f x ≤ 2*(F.card+1) := by
    unfold f
    rw [← card_filter]
    exact traffic (fun x hx => hV x (mem_filter.mp hx).1) _ _
  calc
    _ ≤ ∑ x ∈ clear V F t, (1+f x*z) * z ^ score F R u := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      apply (Nat.pow_le_pow_right hz (debit ht (hV x hx) hd u)).trans
      rw [pow_add,mul_comm]
      apply Nat.mul_le_mul_right
      unfold f
      split <;> simp
    _ = ((clear V F t).card + (∑ x ∈ clear V F t, f x)*z) * z ^ score F R u := by
      rw [← sum_mul, sum_add_distrib, ← sum_mul]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)

lemma cheap (ht : t ∈ R) (hz : 1 ≤ z) (hV : ∀ x ∈ V, x ≤ t)
    (hF : F.card+1 ≤ K) (h : 16*z*K^2 ≤ V.card) (W : Finset ℕ) :
    ∃ x ∈ V, (¬ ∃ u, fan F x u ∧ fan F (t-x) u) ∧
      4*K * pot W z (plant F t x) (R \ {t}) ≤ (4*K+1) * pot W z F R := by
  let P := clear V F t
  have hk : 1 ≤ K := by omega
  have hp : 4*K*(2*(F.card+1)*z) ≤ P.card := by
    have hu := plentiful F V t
    change V.card ≤ _ + P.card at hu
    have h₁ := Nat.pow_le_pow_left hF 2
    have h₂ := Nat.mul_le_mul_left (8*K*z) hF
    nlinarith [Nat.mul_le_mul_right (K^2) hz]
  have hP : P.Nonempty := card_pos.mp ((by positivity : 0 < 4*K*(2*(F.card+1)*z)).trans_le hp)
  have he : ∑ x ∈ P, pot W z (plant F t x) (R \ {t}) ≤
      (P.card + 2*(F.card+1)*z) * pot W z F R := by
    unfold pot
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun u _ => light ht hz hV u F
  have hsum : ∑ x ∈ P, 4*K * pot W z (plant F t x) (R \ {t}) ≤
      ∑ _x ∈ P, (4*K+1) * pot W z F R := by
    rw [← mul_sum, sum_const, smul_eq_mul]
    apply (Nat.mul_le_mul_left _ he).trans
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  obtain ⟨x,hx,hx'⟩ := exists_le_of_sum_le hP hsum
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,hx'⟩

end Erdos749.Hearth
