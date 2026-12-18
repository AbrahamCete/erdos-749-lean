import Erdos749.PrimeCode

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

/-!
The large primes have a price arbitrarily close to one. The cost of the
small primes is independent of the number of generators.
-/

lemma price_product (h : 0 < ρ) (hr : ρ < 1) (hd : 0 < D) (S : Finset ℕ) :
    ∏ p : S, price ρ (weight D p) ≤ (price ρ 1)^(2^D)*(price ρ D)^S.card := by
  have h₁ := price_ge_one h hr (by decide : 0 < 1)
  have h₂ := price_ge_one h hr hd
  change ∏ p ∈ S.attach, price ρ (weight D p.val) ≤ _
  rw [prod_attach S (fun p => price ρ (weight D p))]
  unfold weight
  simp only [apply_ite (price ρ)]
  rw [prod_ite,prod_const,prod_const]
  have hs : (S.filter (· < 2^D)).card ≤ 2^D := by
    refine (card_le_card (show S.filter (· < 2^D) ⊆ range (2^D) from ?_)).trans_eq (card_range _)
    exact fun p hp => mem_range.mpr (mem_filter.mp hp).2
  exact mul_le_mul (pow_le_pow_right₀ h₁ hs) (pow_le_pow_right₀ h₂ (card_filter_le _ _))
    (pow_nonneg (by linarith : 0 ≤ price ρ D) _) (pow_nonneg (by linarith : 0 ≤ price ρ 1) _)

lemma code_budget (h : 0 < ρ) (hr : ρ < 1) (hd : 0 < D) (S : Finset ℕ) (u : ℕ) :
    ((codes S D u).card:ℝ) * ρ^u ≤ (price ρ 1)^(2^D)*(price ρ D)^S.card := by
  let f := fun (p : S) (i : Fin (2^u+1)) => ρ^(weight D p*(i:ℕ))
  have ht : ∀ (p : S) i, 0 ≤ f p i := fun _ _ => (pow_pos h _).le
  have hu : ∑ g ∈ codes S D u, ρ^u ≤ ∑ g : Code S u, ∏ p : S, f p (g p) := by
    refine (sum_le_sum (g := fun g : Code S u => ∏ p : S, f p (g p)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun g _ _ => prod_nonneg (fun p _ => ht p _)))
    intro g hg
    unfold f
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one h.le hr.le (mem_filter.mp hg).2
  rw [sum_const,nsmul_eq_mul,← Fintype.prod_sum f] at hu
  refine hu.trans ((prod_le_prod₀ (fun p _ => sum_nonneg (fun i _ => ht p i)) ?_).trans
    (price_product h hr hd S))
  intro p _
  exact geom_price h hr (by unfold weight; split <;> omega) _

lemma code_rate (h : 0 < ρ) (hr : ρ < 1) (hd : 0 < D) (hs : S.card ≤ R*r) (u : ℕ) :
    ((codes S D (u*r)).card:ℝ) ≤
      (price ρ 1)^(2^D) * (price ρ D ^ R / ρ^u)^r := by
  have hp := price_ge_one h hr hd
  have hp' := price_ge_one h hr (by decide : 0 < 1)
  rw [div_pow,← pow_mul,← pow_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (code_budget h hr hd S _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hs)
    (pow_nonneg (by linarith : 0 ≤ price ρ 1) _))

end Erdos749.Affine
