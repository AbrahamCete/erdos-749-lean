import Erdos749.Truncation

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
A cap-free version of the smoothing inequality. The error on the
first finitely many columns is absolute, and beyond them is absorbed
into a small multiple of the moving mean itself.
-/

def remSum (F : Finset ℕ) (N H : ℕ) :=
  ∑ s ∈ range (2*N+H), meanReps F H s ^ 2 / den s ^ 2

lemma remSum_nn (F : Finset ℕ) (N H : ℕ) : 0 ≤ remSum F N H :=
  sum_nonneg fun _ _ => by positivity

lemma reps_trivial (F : Finset ℕ) (s : ℕ) : reps F s ≤ den s := by
  have hh : ((pairs F).filter (fun p => total p = s)) ⊆ antidiagonal s :=
    fun _ hp => mem_antidiagonal.mpr (mem_filter.mp hp).2
  have h := card_le_card hh
  rw [Nat.card_antidiagonal] at h
  unfold reps countAt den
  exact le_trans (Nat.cast_le.mpr h) (by push_cast; linarith)

lemma mean_trivial (F : Finset ℕ) {H : ℕ} (hp : 0 < H) (s : ℕ) :
    meanReps F H s ≤ den s := by
  rw [meanReps, shifted_count, div_le_iff₀ (by positivity : 0 < (H:ℝ))]
  calc
    _ ≤ ∑ _ ∈ range H, den s := by
      refine sum_le_sum fun i _ => ?_
      split
      · apply (reps_trivial F _).trans
        unfold den
        gcongr
        exact Nat.sub_le _ _
      · exact (den_pos _).le
    _ = _ := by simp [mul_comm]

theorem blended_raw {F : Finset ℕ} {N H : ℕ} (hF : F ⊆ range N) :
    315 * blended F N H - shiftLoss H * remSum F N H ≤
    collisions (pairs F ×ˢ range H) shifted (fun p q => edge p.1 q.1) / (H:ℝ)^2 := by
  let k := fun s => 315 / den s - shiftLoss H / den s ^ 2
  have h := collisions_mono (S := pairs F ×ˢ range H) (f := shifted)
    (k := fun p _ => k (shifted p)) (l := fun p q => edge p.1 q.1)
    (fun _ hx _ hy he => shifted_edge hx hy he)
  rw [collisions_count (shift_range hF H) k] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (sq_nonneg _))
  rw [blended, remSum, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, Finset.sum_div]
  refine sum_le_sum fun s _ => le_of_eq ?_
  unfold k meanReps
  ring

def u (L : ℕ) : ℝ := 1 / (L:ℝ)
def splitAt (L H : ℕ) : ℕ := ⌈shiftLoss H * (L:ℝ)⌉₊
def truncLoss (L H : ℕ) := shiftLoss H * (splitAt L H : ℝ)

lemma remSum_bound (F : Finset ℕ) (N : ℕ) {H L : ℕ} (hp : 0 < H) (hL : 0 < L) :
    shiftLoss H * remSum F N H ≤ truncLoss L H + u L * blended F N H := by
  let T := splitAt L H
  let M := 2*N+H
  let cost := fun s : ℕ => if s < T then shiftLoss H else 0
  have hsmall : ∑ s ∈ range M, cost s ≤ truncLoss L H := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun _ => shiftLoss H)
      (show (range M).filter (· < T) ⊆ range T from
        fun _ hs => mem_range.mpr (mem_filter.mp hs).2) (fun _ _ _ => shiftLoss_nn _)
    rw [sum_filter, sum_const, card_range, nsmul_eq_mul, mul_comm] at hh
    exact hh
  apply le_trans _ (add_le_add_left hsmall _)
  rw [remSum, blended, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have h₀ := shiftLoss_nn H
  have h₁ := den_pos s
  have h₂ : 0 ≤ u L := by unfold u; positivity
  by_cases hs : s < T
  · have hh := pow_le_pow_left₀ (meanReps_nn _ _ _) (mean_trivial F hp s) 2
    have h := mul_le_of_le_one_right h₀ ((div_le_iff₀ (by positivity : 0 < den s^2)).mpr
      (show meanReps F H s ^ 2 ≤ 1 * den s ^ 2 by simpa using hh))
    rw [show cost s = shiftLoss H by exact ite_eq_left hs]
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · have he : shiftLoss H * (L:ℝ) ≤ den s :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr (not_lt.mp hs)).trans
        (by unfold den; linarith))
    rw [show cost s = 0 by exact ite_eq_right hs, zero_add]
    unfold u
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (meanReps F H s))]

lemma u_pos {L : ℕ} (hL : 0 < L) : 0 < u L := by unfold u; positivity
lemma u_le {L : ℕ} (hL : 4 ≤ L) : u L ≤ 1/4 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)

lemma blended_nn (F : Finset ℕ) (N H : ℕ) : 0 ≤ blended F N H :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (den_pos _).le

lemma diagTerm_nn (F : Finset ℕ) : 0 ≤ diagTerm F := integral_nonneg fun _ => sq_nonneg _

theorem uniform_split {F : Finset ℕ} {N H L : ℕ} (hF : F ⊆ range N)
    (hL : 4 ≤ L) (hH : H = L^2) :
    (1-2*u L) * (diagTerm F / 315 + blended F N H) ≤
    energy F N + truncLoss L H := by
  have hp : 0 < H := by rw [hH]; positivity
  have hu := u_pos (show 0 < L by omega)
  have hi := integrated_smoothing F (show 1 ≤ L by omega) hH
  rw [exact_energy hF] at hi
  have hb := mul_le_mul_of_nonneg_left (blended_raw (H := H) hF)
    (show 0 ≤ 1-u L by linarith [u_le hL])
  have he := mul_nonneg hu.le (mul_nonneg (shiftLoss_nn H) (remSum_nn F N H))
  have hs := remSum_bound F N hp (L := L) (by omega)
  have hd := mul_nonneg hu.le (diagTerm_nn F)
  have hm := mul_nonneg hu.le (blended_nn F N H)
  have ht : 0 ≤ truncLoss L H := mul_nonneg (shiftLoss_nn _) (Nat.cast_nonneg _)
  change (1-u L) * _ ≤ _ at hi
  linarith only [hi, hb, he, hs, hd, hm, ht]

end Erdos749
