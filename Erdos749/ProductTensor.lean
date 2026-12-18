import Erdos749.ProductBound
import Erdos749.ProductEncoding

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

variable {I : Type} [Fintype I] {D : I → Finset ℕ}

/-!
Repetitions in the product encoding cause no problem, and arbitrary
subsets of a Cartesian box may be used. The digit caps need not have
the same origin as the output cap.
-/

theorem power_tensor (h : F ⊆ box D) (q : ℕ) :
    power F q ≤ ∏ i, power (D i) q := by
  refine (sum_le_sum_of_subset h).trans ?_
  unfold box
  refine (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans_eq ?_
  unfold encode
  simp_rw [← prod_pow]
  refine (Fintype.prod_sum (κ := fun i => ↥(D i)) (fun _ x => x.val^q)).symm.trans ?_
  exact prod_congr rfl fun i _ => sum_coe_sort (D i) (·^q)

theorem tensor_save {u : I → ℕ} (h : F ⊆ box D)
    (hh : ∀ i, 2 ≤ u i) (hu : ∀ i, ∀ x ∈ D i, x ≤ u i)
    (hd : ∀ i n, ways (D i) (D i) n ≤ C) {q : ℕ} (hq : 4*C ≤ q) :
    4^Fintype.card I*(power F q)^2 ≤ 3^Fintype.card I*(∏ i, u i)^(2*q+1) := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (power_tensor h q) 2)).trans ?_
  have hm := Finset.prod_le_prod (s := univ) (fun i _ => power_save (hh i) (hu i) (hd i) hq)
  simpa only [prod_mul_distrib,prod_pow,prod_const,card_univ] using hm

lemma save_to_size {q m n : ℕ} (h : m*(power F q)^2 ≤ n*H^(2*q+1))
    (hf : 2 ≤ F.card) (hc : ∀ t, ways F F t ≤ C) :
    m*(F.card^2)^(2*q+1) ≤ n*(24*C)^(2*q)*H^(2*q+1) := by
  calc
    _ = m*(F.card^(2*q+1))^2 := by rw [← pow_mul,← pow_mul,mul_comm (2:ℕ)]
    _ ≤ m*((24*C)^q*power F q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (power_lower hf hc q) _)
    _ = (24*C)^(2*q)*(m*(power F q)^2) := by rw [mul_pow ((24*C)^q),← pow_mul,mul_comm q]; ring
    _ ≤ (24*C)^(2*q)*(n*H^(2*q+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- A capped subset of a product of capped digits loses exponentially
in the number of digits. Factorization need not be unique. -/
theorem tensor_loss {u : I → ℕ} (h : F ⊆ box D)
    (hh : ∀ i, 2 ≤ u i) (hu : ∀ i, ∀ x ∈ D i, x ≤ u i)
    (hd : ∀ i n, ways (D i) (D i) n ≤ C)
    (hf : 2 ≤ F.card) (hc : ∀ t, ways F F t ≤ C) :
    4^Fintype.card I*(F.card^2)^(8*C+1) ≤
      3^Fintype.card I*(24*C)^(8*C)*(∏ i, u i)^(8*C+1) := by
  simpa only [show 2*(4*C) = 8*C by ring] using
    save_to_size (tensor_save h hh hu hd (le_refl _)) hf hc

end Erdos749.Multiplicative
