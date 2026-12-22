import Erdos749.ReedLabels

/-! Second-moment coverage with a loss for nonunit draws. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed
open scoped BigOperators

variable {U I : Type*} [Fintype U]

def trials (T : Finset I) (f : I → U → ℝ) (u : U) := ∑ i ∈ T, f i u

structure Hits (T : Finset I) (f : I → U → ℝ) (p ρ : ℝ) : Prop where
  positive : 0 ≤ p
  first : ∀ i ∈ T, (𝔼 u, f i u) = ρ * p
  square : ∀ i ∈ T, (𝔼 u, (f i u)^2) ≤ p
  cross : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (𝔼 u, f i u * f j u) ≤ p^2

namespace Hits

variable {p ρ : ℝ} {T : Finset I} {f : I → U → ℝ} (H : Hits T f p ρ)
include H

lemma mean : (𝔼 u, trials T f u) = ρ * (#T * p) := by
  unfold trials
  rw [expect_sum_comm]
  calc
    _ = ∑ _ ∈ T, ρ * p := sum_congr rfl H.first
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

lemma row {i : I} (hi : i ∈ T) :
    ∑ j ∈ T, (𝔼 u, f i u * f j u) ≤ p + #T * p^2 := by
  rw [← add_sum_erase _ _ hi]
  apply add_le_add
  · simpa only [pow_two] using H.square i hi
  · have hh := sum_le_card_nsmul (T.erase i)
      (fun j => 𝔼 u, f i u * f j u) (p^2) (fun j hj =>
        H.cross i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    rw [nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (sq_nonneg _))

lemma second : (𝔼 u, (trials T f u)^2) ≤ #T * p + (#T * p)^2 := by
  unfold trials
  simp only [pow_two,sum_mul,mul_sum,expect_sum_comm]
  have hi := sum_le_card_nsmul T (fun i => ∑ j ∈ T, 𝔼 u, f i u * f j u)
    (p + #T * p^2) fun _ hi => H.row hi
  rw [nsmul_eq_mul] at hi
  rw [sum_comm]
  refine hi.trans (le_of_eq ?_)
  ring

lemma variance [Nonempty U] :
    (𝔼 u, (trials T f u - #T * p)^2) ≤ #T * p + 2 * (1 - ρ) * (#T * p)^2 := by
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,
    ← expect_mul,← mul_expect,expect_const univ_nonempty]
  rw [H.mean]
  linarith [H.second]

theorem spread [Nonempty U] (hp : 0 < #T * p) (e : U → Prop)
    (he : ∀ u, e u → trials T f u = 0) :
    (𝔼 u, if e u then (1:ℝ) else 0) ≤ 1 / (#T * p) + 2 * (1 - ρ) := by
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hp),expect_mul]
  refine le_trans (b:=𝔼 u, (trials T f u - #T * p)^2) (expect_le_expect ?_)
    (H.variance.trans (le_of_eq ?_))
  · intro u _
    split
    · next hu => simp [he u hu]
    · simp [sq_nonneg]
  · rw [add_mul,one_div, inv_mul_eq_div, sq (#T * p), mul_div_cancel_right₀ _ hp.ne']

end Hits

end Erdos749.Reed
