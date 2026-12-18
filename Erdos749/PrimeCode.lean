import Erdos749.Profiles

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

/-!
A finite Kraft bound for prime valuations. A unit of p-adic exponent
costs one bit below 2^D and D bits for every larger prime.
-/

def weight (D p : ℕ) := if p < 2^D then 1 else D

lemma bit_bound (p D n : ℕ) :
    2^(weight D p*n.factorization p) ≤ p^n.factorization p := by
  by_cases hp : Nat.Prime p
  · rw [pow_mul]
    apply Nat.pow_le_pow_left
    unfold weight
    split
    · simpa using hp.two_le
    · omega
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

lemma partial_product (S : Finset ℕ) (ha : 0 < a) :
    ∏ p ∈ S, p^a.factorization p ≤ a := by
  have he : ∏ p ∈ S ∩ a.primeFactors, p^a.factorization p =
      ∏ p ∈ S, p^a.factorization p := by
    refine prod_subset inter_subset_left ?_
    intro p hp h
    have hh : a.factorization p = 0 := by
      by_cases h₁ : Nat.Prime p
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun hd => h (mem_inter.mpr ⟨hp,(Nat.mem_primeFactors_of_ne_zero ha.ne').mpr ⟨h₁,hd⟩⟩))
      · exact Nat.factorization_eq_zero_of_not_prime _ h₁
    rw [hh,pow_zero]
  rw [← he]
  refine LE.le.trans ?_ (Nat.prod_primeFactors_pow_factorization ha.ne').symm.le
  exact prod_le_prod_of_subset_of_one_le inter_subset_right
    (fun p hp _ => Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp hp).1.pos)

lemma weighted_bits (S : Finset ℕ) (D : ℕ) (ha : 0 < a) (hu : a ≤ 2^u) :
    ∑ p ∈ S, weight D p*a.factorization p ≤ u := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum]
  exact (prod_le_prod (fun p _ => bit_bound p D a)).trans ((partial_product S ha).trans hu)

abbrev Code (S : Finset ℕ) (u : ℕ) := S → Fin (2^u+1)

def codes (S : Finset ℕ) (D u : ℕ) :=
  univ.filter (fun f : Code S u => ∑ p : S, weight D p*(f p : ℕ) ≤ u)

lemma code_exists (S : Finset ℕ) (D : ℕ) (ha : 0 < a) (hu : a ≤ 2^u) :
    ∃ f ∈ codes S D u, ∀ p : S, (f p : ℕ) = a.factorization p := by
  let f : Code S u := fun p => ⟨a.factorization p, (Nat.factorization_lt _ ha.ne').trans_le
    (hu.trans (Nat.le_succ _))⟩
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,fun _ => rfl⟩
  change ∑ p ∈ S.attach, weight D p.val*a.factorization p.val ≤ u
  rw [sum_attach S (fun p => weight D p*a.factorization p)]
  exact weighted_bits S D ha hu

def price (ρ : ℝ) (D : ℕ) := (1-ρ^D)⁻¹

lemma price_ge_one (h : 0 < ρ) (hr : ρ < 1) (hd : 0 < D) : 1 ≤ price ρ D := by
  have hp := pow_lt_one₀ h.le hr hd.ne'
  rw [price,← one_div,le_div_iff₀ (by linarith)]
  linarith [pow_pos h D]

lemma geom_price (h : 0 < ρ) (hr : ρ < 1) (hd : 0 < D) (u : ℕ) :
    ∑ i : Fin (u+1), ρ^(D*(i:ℕ)) ≤ price ρ D := by
  have hp := pow_lt_one₀ h.le hr hd.ne'
  simp_rw [pow_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ρ^D)^i),geom_sum_eq hp.ne,
    price,← one_div,← neg_div_neg_eq _ (ρ^D-1),neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_pos (pow_pos h D) (u+1)]) (by linarith)

end Erdos749.Affine
