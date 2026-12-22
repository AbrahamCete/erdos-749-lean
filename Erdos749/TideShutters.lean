import Erdos749.TideArc

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
variable [NeZero P]

lemma geometric (k : ZMod P) (n : ℕ) :
    ‖∑ j ∈ range n, ZMod.stdAddChar (-k) ^ j‖ ≤ n := by
  apply (norm_sum_le _ _).trans
  simp [norm_pow]

lemma lens (k : ZMod P) (hL : 0 < L) : ‖kernel L k‖ ≤ 1 := by
  rw [kernel, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (L : ℝ)), one_mul]
  exact geometric k L

lemma early (k : ZMod P) (hL : 0 < L) :
    ‖kernel L k - 1‖ ≤ L * (8 * freq k / (P : ℝ)) := by
  let z := ZMod.stdAddChar (-k)
  have he : kernel L k - 1 = (∑ j ∈ range L, (z^j - 1)) / L := by
    rw [sum_sub_distrib, sub_div]
    simp [kernel, z, hL.ne']
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (L : ℝ))]
  have hh (j) (hj : j ∈ range L) : ‖z^j - 1‖ ≤ L * (8 * freq k / (P : ℝ)) := by
    rw [← geom_sum_mul z, norm_mul]
    exact mul_le_mul ((geometric k j).trans (by exact_mod_cast (mem_range.mp hj).le))
      (arc k).2 (norm_nonneg _) (by positivity)
  have h := norm_sum_le_of_le (range L) hh
  simpa only [sum_const, nsmul_eq_mul, card_range, mul_comm (L : ℝ)] using h

lemma late (k : ZMod P) (hL : 0 < L) :
    ‖kernel L k‖ * (L * (freq k / (P : ℝ))) ≤ 2 := by
  have ht := norm_sub_le (ZMod.stdAddChar (-k)^L) 1
  simp only [norm_pow, unit, one_pow, norm_one, one_add_one_eq_two] at ht
  have he : kernel L k * (L * (ZMod.stdAddChar (-k) - 1)) = ZMod.stdAddChar (-k)^L - 1 := by
    rw [← mul_assoc, kernel, div_mul_cancel₀ _ (by exact_mod_cast hL.ne' : (L : ℂ) ≠ 0), geom_sum_mul]
  rw [← he, norm_mul, norm_mul, Complex.norm_natCast] at ht
  exact le_trans (by gcongr; exact (arc k).1) ht

/-- Neither a bounded number of bins around zero nor frequencies a
fixed fraction of the circumference away from zero. -/
def belt (P D : ℕ) [NeZero P] : Finset (ZMod P) :=
  univ.filter fun k => D ≤ freq k ∧ D * freq k ≤ P

lemma outside {k : ZMod P} (hk : k ∉ belt P D)
    (hj : 0 < j) (hd : 0 < D) (hl : 2*D*j ≤ L) (hm : L ≤ M) (hu : 8*D*j*M ≤ P) :
    ‖kernel M k - kernel L k‖ ≤ 2 / (j : ℝ) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos _
  have hx : (0 : ℝ) < j := by positivity
  have hy : 0 < L := (by positivity : 0 < 2 * D * j).trans_le hl
  have hb : 0 < M := hy.trans_le hm
  simp only [belt, mem_filter, mem_univ, true_and, not_and] at hk
  by_cases hh : D ≤ freq k
  · have hh' : P ≤ D * freq k := le_of_not_ge (hk hh)
    have hc (i : ℕ) (hi : L ≤ i) : ‖kernel i k‖ ≤ 1 / (j : ℝ) := by
      have ha : 2*j*P ≤ i * freq k := calc
        _ ≤ 2*j*(D*freq k) := Nat.mul_le_mul_left _ hh'
        _ = 2*D*j*freq k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (hl.trans hi)
      have hd' : (2 : ℝ)*j ≤ i * (freq k / (P : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hp]
        exact_mod_cast ha
      rw [le_div_iff₀ hx]
      have ht := (mul_le_mul_of_nonneg_left hd' (norm_nonneg (kernel i k))).trans
        (late k (hy.trans_le hi))
      linarith
    exact (norm_sub_le _ _).trans ((add_le_add (hc M hm) (hc L le_rfl)).trans_eq (by ring))
  · have hc (i : ℕ) (hi : 0 < i) (hi' : i ≤ M) : ‖kernel i k - 1‖ ≤ 1 / (j : ℝ) := by
      apply (early k hi).trans
      rw [← mul_div_assoc, div_le_div_iff₀ hp hx, one_mul]
      have hw : i * (8*freq k) * j ≤ P := by
        rw [show i * (8*freq k) * j = 8*freq k*j*i by ring]
        exact le_trans (by gcongr; omega) hu
      exact_mod_cast hw
    rw [show kernel M k - kernel L k = (kernel M k - 1) - (kernel L k - 1) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hc M hb le_rfl) (hc L hy hm)).trans_eq (by ring))

end Erdos749.Tide
