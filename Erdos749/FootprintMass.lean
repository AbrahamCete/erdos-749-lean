import Erdos749.FootprintEscape

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

open Erdos749.Width
variable {A : Set ℕ} {C : ℝ} {m i j n : ℕ}

/-!
Mass concentration version. At band i choose any modulus at least
4^i, and any 2^i residues. No coherence across bands is required.
-/

theorem residue_concentration {P : ℕ → Finset ℕ} {Q : ℕ → ℕ}
    (hF : F ⊆ range (4^m)) (hc : BoundedRep F C)
    (hP : ∀ i ≤ m, P i ⊆ F) (hQ : ∀ i ≤ m, 4^i ≤ Q i)
    (hB : ∀ i ≤ m, modCount (P i) (Q i) ≤ 2^i) :
    ∑ i ∈ range (m+1), ((P i).card:ℝ)^4 ≤
      6*C*(4:ℝ)^m*(F.card:ℝ)^2 := by
  have hh := footprint_budget (B := fun i => 2^i) hF hP hQ hB
  have hu := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (addEnergy_le hc) (by norm_num)) (by positivity))
  refine LE.le.trans ?_ (hu.trans_eq (by ring))
  refine sum_le_sum fun i _ => le_of_eq ?_
  push_cast
  rw [← pow_mul,mul_comm i,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  field_simp

theorem many_footprints {P : ℕ → Finset ℕ} {Q : ℕ → ℕ}
    {J : Finset ℕ} {α d : ℝ} (hF : F ⊆ range (4^m)) (hc : BoundedRep F C)
    (hJ : J ⊆ range (m+1)) (hP : ∀ i ≤ m, P i ⊆ F) (hQ : ∀ i ≤ m, 4^i ≤ Q i)
    (hB : ∀ i ≤ m, modCount (P i) (Q i) ≤ 2^i)
    (ha : 0 ≤ α) (hd : 0 < d) (hu : d * (4:ℝ)^m ≤ (F.card:ℝ)^2)
    (hr : ∀ i ∈ J, α*F.card ≤ ((P i).card:ℝ)) :
    (J.card:ℝ)*α^4*d ≤ 6*C := by
  have he : (J.card:ℝ)*(α*F.card)^4 ≤ 6*C*(4:ℝ)^m*(F.card:ℝ)^2 := by
    refine LE.le.trans ?_ (residue_concentration hF hc hP hQ hB)
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun i hi => pow_le_pow_left₀ (by positivity) (hr i hi) 4)).trans
      (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity))
  have hp := lt_of_lt_of_le (by positivity : 0 < d*(4:ℝ)^m) hu
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^m*(F.card:ℝ)^2 from mul_pos (by positivity) hp)
  have hh := mul_le_mul_of_nonneg_left hu
    (show (0:ℝ) ≤ J.card*α^4*(F.card:ℝ)^2 by positivity)
  linarith only [he,hh]

end Erdos749.Projection
