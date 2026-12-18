import Erdos749.FootprintBand
import Mathlib.Algebra.Order.Chebyshev

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

open Erdos749.Width
variable {A : Set ℕ} {C : ℝ} {m i j n : ℕ}

/-!
A quantitative estimate for the reciprocal square of the footprint.
The subset tested at a cut may change with the cut.
-/

theorem residue_mass (F : Finset ℕ) (q : ℕ) :
    (F.card:ℝ)^2 ≤ (modCount F q:ℝ) * same F (· % q) := by
  let f := fun a => a%q
  have hh (a) (ha : a ∈ F) : f a ∈ F.image f := mem_image_of_mem f ha
  have he : (F.card:ℝ) = ∑ z ∈ F.image f, countAt F f z := by
    simpa using group_count hh (fun _ => 1)
  have he' : same F f = ∑ z ∈ F.image f, (countAt F f z)^2 := by
    rw [same,group_count hh (countAt F f)]
    simp only [sq]
  change _ ≤ (↑(F.image f).card:ℝ)*same F f
  rw [he,he']
  exact sq_sum_le_card_mul_sum_sq

lemma scaled_band {b : ℕ} (hi : i ≤ m) (h : modCount F q ≤ b) :
    (4:ℝ)^i*(F.card:ℝ)^4 / (b:ℝ)^2 ≤
      (4:ℝ)^m * (same F (· % q) / 2^(m-i))^2 := by
  have hh : (F.card:ℝ)^2 ≤ b * same F (· % q) :=
    (residue_mass F q).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (same_nn _ _))
  have he : (F.card:ℝ)^4 ≤ (b:ℝ)^2 * same F (· % q)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hh _
  have hx : (4:ℝ)^m = 4^i * (2^(m-i))^2 := by
    rw [← pow_mul,mul_comm (m-i),pow_mul,show (2:ℝ)^2 = 4 by norm_num,
      ← pow_add,Nat.add_sub_of_le hi]
  by_cases hz : b = 0
  · rw [hz]; simp; positivity
  rw [hx,div_pow,mul_assoc, mul_div_cancel₀ _ (by positivity : ((2:ℝ)^(m-i))^2 ≠ 0),
    div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 4^i)).trans_eq (by ring)

theorem footprint_budget {P : ℕ → Finset ℕ} {Q B : ℕ → ℕ} (hF : F ⊆ range (4^m))
    (hP : ∀ i ≤ m, P i ⊆ F) (hQ : ∀ i ≤ m, 4^i ≤ Q i)
    (hB : ∀ i ≤ m, modCount (P i) (Q i) ≤ B i) :
    ∑ i ∈ range (m+1), (4:ℝ)^i*((P i).card:ℝ)^4 / (B i:ℝ)^2 ≤
      (4:ℝ)^m * (6 * addEnergy F) := by
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left (band_frame hF hP hQ) (by positivity))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi =>
    scaled_band (Nat.lt_succ_iff.mp (mem_range.mp hi)) (hB i (Nat.lt_succ_iff.mp (mem_range.mp hi)))

end Erdos749.Projection
