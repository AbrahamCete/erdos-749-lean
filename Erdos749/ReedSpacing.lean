import Erdos749.ReedLabels
import Erdos749.ReedBoards

/-! The direction-separated layout is compatible with additive label
generation. The charge is averaged over all possible generators. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K] {s t h w r : ℕ}

def fault (B : Finset (Label t)) (D : Finset K) (f : Label t → K) :=
  (∑ i ∈ B, if f i = 0 then (1:ℝ) else 0) +
  ∑ i ∈ B, ∑ j ∈ B, if i ≠ j ∧ f i / f j ∈ D then (1:ℝ) else 0

omit [Fintype K] in
lemma fault_nn (B : Finset (Label t)) (D : Finset K) (f : Label t → K) :
    0 ≤ fault B D f :=
  add_nonneg (sum_nonneg fun _ _ => by split <;> norm_num)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)

omit [Fintype K] in
lemma no_fault {B : Finset (Label t)} {D : Finset K} {f : Label t → K} (hf : fault B D f < 1) :
    (∀ i ∈ B, f i ≠ 0) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → f i / f j ∉ D) := by
  let g (i j : Label t) := if i ≠ j ∧ f i / f j ∈ D then (1:ℝ) else 0
  let b (i : Label t) := if f i = 0 then (1:ℝ) else 0
  have hb (i : Label t) (h : i ∈ B) : 0 ≤ b i := by unfold b; split <;> norm_num
  have hg (i j : Label t) (h : j ∈ B) : 0 ≤ g i j := by unfold g; split <;> norm_num
  have hh (i : Label t) (h : i ∈ B) : 0 ≤ ∑ j ∈ B, g i j := sum_nonneg (hg i)
  change (∑ i ∈ B, b i) + ∑ i ∈ B, ∑ j ∈ B, g i j < 1 at hf
  constructor
  · intro i hi he
    have := single_le_sum hb hi
    have : b i = 1 := by simp [b,he]
    linarith [sum_nonneg hh]
  · intro i hi j hj hn he
    have := (single_le_sum (hg i) hj).trans (single_le_sum hh hi)
    have : g i j = 1 := by simp [g,hn,he]
    linarith [sum_nonneg hb]

lemma rotate_ratio (D : Finset K) (hd : (0 : K) ∈ D) :
    (𝔼 q : K × K, if q.1 / q.2 ∈ D then (1:ℝ) else 0) ≤
      (#D + 1 : ℝ) / Fintype.card K := by
  rw [← univ_product_univ,expect_product,expect_comm]
  let f (y : K) := (if y = 0 then (1:ℝ) else 0) + (#D : ℝ) / Fintype.card K
  refine le_trans (b:=𝔼 y, f y) (expect_le_expect ?_) ?_
  · intro y _
    by_cases h : y = 0
    · simp [f,h,hd,expect_const,univ_nonempty]
      positivity
    have he : (𝔼 x : K, if x/y ∈ D then (1:ℝ) else 0) =
        𝔼 x : K, if x ∈ D then (1:ℝ) else 0 := by
      exact Fintype.expect_equiv (Equiv.mulRight₀ y⁻¹ (inv_ne_zero h)) _ _
        (fun x => by simp [div_eq_mul_inv])
    simp [he, f, h, expect_eq_sum_div_card]
  · unfold f
    rw [expect_add_distrib,expect_const univ_nonempty,expect_eq_sum_div_card]
    simp [add_div,add_comm]

lemma fee_ratio (D : Finset K) (hd : (0 : K) ∈ D)
    {i j : Label t} (hi : i.Nonempty) (hj : j.Nonempty) :
    (𝔼 u : Fin t → K, if i ≠ j ∧ tag u i / tag u j ∈ D then (1:ℝ) else 0) ≤
      (#D + 1 : ℝ) / Fintype.card K := by
  by_cases hn : i = j
  · simp [hn]
    positivity
  simp only [ne_eq,hn,not_false_eq_true,true_and]
  exact ((joint hi hj hn (V:=K) fun q => if q.1 / q.2 ∈ D then (1:ℝ) else 0).le).trans
    (rotate_ratio D hd)

lemma fault_avg (D : Finset K) (hd : (0 : K) ∈ D) :
    (𝔼 u : Fin t → K, fault (tags t) D (tag u)) ≤
      (#(tags t) : ℝ) / Fintype.card K +
      #(tags t) * (#(tags t) * ((#D + 1 : ℝ) / Fintype.card K)) := by
  unfold fault
  rw [expect_add_distrib,expect_sum_comm,expect_sum_comm]
  apply add_le_add
  · rw [← mul_one (#(tags t) : ℝ),mul_div_assoc,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    have he := simple (V:=K) (mem_tags.mp hi) (fun x => if x = 0 then (1:ℝ) else 0)
    simpa [expect_eq_sum_div_card] using he.le
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    rw [expect_sum_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun j hj => fee_ratio D hd (mem_tags.mp hi) (mem_tags.mp hj)

omit [Fintype K] in
lemma space_of_fee (H : Place K h) {B : Finset (Label t)} {f : Label t → K}
    (hf : fault B (ratios H (w-r)) f < 1) :
    Spaced H w r B (fun i => (f i)⁻¹) := by
  obtain ⟨hn,hb⟩ := no_fault hf
  refine ⟨fun i hi => inv_ne_zero (hn i hi),?_⟩
  intro i hi j hj hne
  simpa only [inv_div_inv] using hb i hi j hj hne

end Erdos749.Reed
