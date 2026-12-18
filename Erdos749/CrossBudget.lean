import Erdos749.Miss

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Angular

/-!
A one-sided harmonic Cauchy estimate controls mixed sums. No assumption
on the pointwise counts, or on coverage below K, is made.
-/

def weightSum (F : Finset ℕ) := ∑ b ∈ F, 1 / pt b
def endpoint (A : Set ℕ) (K : ℕ) := (preCount A K)^2 / pt K

variable {F : Finset ℕ} {K N : ℕ}

lemma endpoint_nn (A : Set ℕ) (K : ℕ) : 0 ≤ endpoint A K :=
  div_nonneg (sq_nonneg _) (pt_pos _).le

lemma weight_cs (hF : F ⊆ range N) (hf : Above F K) :
    pt K * weightSum F ^ 2 ≤ 2 * energy F N := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (firstMoment_energy F N) (by norm_num))
  have he : firstMoment F N = ∑ p ∈ pairs F, 1 / den (total p) := by
    rw [sum_reps hF (fun k => 1 / den k), firstMoment]
    exact sum_congr rfl fun s _ => by ring
  rw [weightSum,sq,Finset.sum_mul_sum,
    ← sum_product' (f := fun a b => 1 / pt a * (1 / pt b)),he,
    Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h₁ := pt_pos p.1
  have h₂ := pt_pos p.2
  have h₃ := den_pos (total p)
  have hu : pt K ≤ pt p.1 := by unfold pt; gcongr; exact hf _ (mem_product.mp hp).1
  have hv : pt K ≤ pt p.2 := by unfold pt; gcongr; exact hf _ (mem_product.mp hp).2
  field_simp
  rw [show den (total p) = pt p.1 + pt p.2 by unfold den pt total; push_cast; ring]
  linarith only [mul_le_mul_of_nonneg_right hu h₂.le,mul_le_mul_of_nonneg_right hv h₁.le]

lemma weight_core (A : Set ℕ) (K N : ℕ) :
    pt K * weightSum (box (core A K N) (N/2)) ^ 2 ≤ 2 * Q (core A K N) N := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (energy_le_Q _ _) (by norm_num))
  exact weight_cs (box_range _ _) fun _ h => (mem_box.mp h).2.2.1

lemma miss_total (A : Set ℕ) (K N : ℕ) :
    ∑ s ∈ range N, miss A K N s ≤ 2 + endpoint A K +
      preCount A K * weightSum (box (core A K N) (N/2)) := by
  have ha := toll_sum (box A K) (box A K) (f := fun _ => 1 / pt K)
    (fun _ => (one_div_pos.mpr (pt_pos K)).le) N
  have hb := toll_sum (box A K) (box (core A K N) (N/2))
    (f := fun b => 1 / pt b) (fun _ => (one_div_pos.mpr (pt_pos _)).le) N
  have hc : (N:ℝ) * (2 / pt N) ≤ 2 := by
    have := pt_pos N
    field_simp
    unfold pt
    linarith
  rw [sum_const,nsmul_eq_mul] at ha
  have he : (box A K).card * ((box A K).card * (1 / pt K)) = endpoint A K := by
    unfold endpoint preCount
    ring
  rw [he] at ha
  unfold miss
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (add_le_add hc ha) hb

lemma miss_absorbed (A : Set ℕ) (K N : ℕ) {D δ : ℝ} (hd : 0 ≤ D) (he : 0 < δ) :
    D * (∑ s ∈ range N, miss A K N s) ≤
      δ * Q (core A K N) N + 2*D + (D + 2*D^2/δ) * endpoint A K := by
  let w := weightSum (box (core A K N) (N/2))
  have hx := endpoint_Young (d := 1 / pt K) (r := w)
    (w := D * preCount A K) (one_div_pos.mpr (pt_pos K)) (half_pos he)
  have hy : D * preCount A K * w ≤
      (δ/2) * (pt K * w^2) + (2*D^2/δ) * endpoint A K := by
    unfold endpoint
    rw [one_div, div_inv_eq_mul] at hx
    convert hx using 1 <;> ring
  unfold w at hy
  linarith only [mul_le_mul_of_nonneg_left (miss_total A K N) hd,hy,
    mul_le_mul_of_nonneg_left (weight_core A K N) he.le]

end Erdos749.Angular
