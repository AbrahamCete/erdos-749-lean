import Erdos749.Orientation

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Surcharge for the high-multiplicity tail. The diagonal price is
bounded independently of the size of the fiber, even on odd levels.
-/

def excess (g k : ℕ) : ℝ :=
  if 2*g < k then ((k:ℝ)-2)*(k-2*(g:ℝ)) else 0

def fees (A : Set ℕ) (g N : ℕ) := ∑ s ∈ range N, excess g (sumRep A s) / den s

variable {d : Data} {g M : ℕ} {s : ℕ} {F : Finset ℕ} {A : Set ℕ}

lemma excess_nn (hg : 1 < g) (k : ℕ) : 0 ≤ excess g k := by
  unfold excess
  split
  next h =>
    have : 2*(g:ℝ) < k := by exact_mod_cast h
    have : 1 < (g:ℝ) := by exact_mod_cast hg
    exact mul_nonneg (by linarith) (by linarith)
  · exact le_rfl

lemma central_bound (h : d.Valid g) (hs : ∀ a ∈ F, a ∈ A) (s : ℕ) :
    (∑ p ∈ bag F s, if p.1 = p.2 then central d g else 0) ≤ central d g * exceptional A s := by
  have hn := central_nn h
  let c := (s/2,s/2)
  have he (p : Pair) (hp : p ∈ bag F s) :
      (if p.1 = p.2 then central d g else 0) ≤
        (if p = c then central d g * exceptional A s else 0) := by
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    unfold total at ht
    split
    next h =>
      have hm : p = c := Prod.ext (by dsimp [c]; omega) (by dsimp [c]; omega)
      have ha : ∃ a ∈ A, a+a=s := ⟨p.1, hs _ (mem_product.mp hp).1, by omega⟩
      rw [ite_eq_left hm,exceptional, ite_eq_left ha, mul_one]
    · split
      · exact mul_nonneg hn (exceptional_nn _ _)
      · exact le_rfl
  apply (sum_le_sum he).trans
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact mul_nonneg hn (exceptional_nn _ _)

lemma split_max (h : d.Limited g M) (S : Finset Pair) :
    factor g * (M:ℝ) * (∑ p ∈ S, splitPay d g p) ≤ S.card * (d.scale:ℝ) := by
  have he (p : Pair) : factor g * (M:ℝ) * splitPay d g p ≤ d.scale := by
    unfold splitPay
    rw [mul_comm (factor g),mul_assoc,mul_div_cancel₀ _ (factor_pos h.valid.gt).ne']
    exact h.small _ (location_mem _)
  rw [Finset.mul_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S) fun p _ => he p

lemma split_correction (h : d.Limited g M) (S : Finset Pair) {k : ℕ} (hk : S.card ≤ k) :
    (2*(S.card:ℝ) - 4*g) * (∑ p ∈ S, splitPay d g p) ≤
      (d.scale:ℝ) * excess g k / M := by
  have hg := h.valid.gt
  have hg' : 2 ≤ (g:ℝ) := by exact_mod_cast (show 2 ≤ g by omega)
  have hm : 0 < (M:ℝ) := by exact_mod_cast h.pos
  have hc : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  have hn := sum_nonneg (s := S) (fun p _ => split_nn h.valid p)
  by_cases hh : S.card ≤ 2*g
  · have hh' : (S.card:ℝ) ≤ 2*g := by exact_mod_cast hh
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn).trans
      (div_nonneg (mul_nonneg hc.le (excess_nn hg k)) hm.le)
  have hk' : (S.card:ℝ) ≤ k := by exact_mod_cast hk
  have he : 2*(g:ℝ) < k := by exact_mod_cast (show 2*g < k by omega)
  have hs : 4 * (M:ℝ) * (∑ p ∈ S, splitPay d g p) ≤ (k:ℝ) * d.scale := by
    apply le_trans _ ((split_max h S).trans (mul_le_mul_of_nonneg_right hk' hc.le))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4 ≤ factor g by unfold factor; linarith) hm.le) hn
  rw [excess, ite_eq_left (show 2*g < k by omega),le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hk' (mul_nonneg hm.le hn),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:ℝ)-2*g by linarith),
    mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith)
      (mul_nonneg (show 0 ≤ (k:ℝ)-2*g by linarith) hc.le)]

lemma rebate_total (h : d.Valid g) (hs : ∀ a ∈ F, a ∈ A) (s : ℕ) :
    (d.scale:ℝ) * charge (beta g) (reps F s) ≤
      (∑ p ∈ bag F s, val d.credit (location p)) -
      (∑ p ∈ bag F s, ∑ q ∈ bag F s, score d p q) +
      (2*reps F s-4*g) * (∑ p ∈ bag F s, splitPay d g p) + central d g * exceptional A s := by
  let S := bag F s
  have hu := sum_le_sum (s := S) fun p hp => orientation_sum h hp
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib] at hu
  have hl := sum_congr (s₁ := S) rfl fun p _ => rebate_eq h.gt d p
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at hl
  have hm : (∑ p ∈ S, ∑ q ∈ S, model d g p q) =
      (S.card:ℝ)^2 * d.scale + 2 * S.card * (∑ p ∈ S, splitPay d g p) := by
    simp only [model,sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum]; ring
  rw [hm] at hu
  have he : reps F s = (S.card:ℝ) := rfl
  rw [he,charge]
  dsimp only [S] at *
  linarith only [hu,hl,central_bound h hs s]

end Erdos749.Angular
