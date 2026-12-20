import Erdos749.ShearLabels

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! The two differences of three distinct labels on one sphere have
a nonvanishing two-column minor. No distributional model is used. -/

def gap (p q i : ℕ) : ℤ := x i p - (x i q:ℤ)

def minor (a b c i j : ℕ) : ℤ :=
  gap b a i * gap c a j - gap c a i * gap b a j

lemma gap_ne {l i a b : ℕ} (h : i < l) :
    (gap a b i).natAbs < 2^(2*l) := by
  have ha := (x_lt i a).trans_le
    (show radix i ≤ 2^(2*l) from Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb := (x_lt i b).trans_le
    (show radix i ≤ 2^(2*l) from Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold gap
  omega

lemma minor_small {l i j : ℕ} (hi : i < l) (hj : j < l) (a b c) :
    (minor a b c i j).natAbs < (2:ℕ)^(2*l) * 2^(2*l) * 2 := by
  have hh (u v w z) : (gap u v i * gap w z j).natAbs < (2:ℕ)^(2*l) * 2^(2*l) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_lt_mul_of_lt_of_lt (gap_ne hi) (gap_ne hj)
  unfold minor
  apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
  have := hh b a c a
  have := hh c a b a
  omega

lemma radius_cast (l a) : (radius l a:ℤ) = ∑ i ∈ range l, (x i a:ℤ)^2 := by
  simp [radius]

lemma square_line (α β A B C : ℤ) (h : α*(C-A) = β*(B-A)) :
    α^2 * (C^2 - A^2) = α*β*(B^2-A^2) + β*(β-α)*(B-A)^2 := by
  linear_combination (α*(C+A)+β*(B-A))*h

lemma sphere_line {l a b c : ℕ} (hb : radius l a = radius l b)
    (hc : radius l a = radius l c) (α β : ℤ)
    (h : ∀ i < l, α*gap c a i = β*gap b a i) :
    β*(β-α)*(∑ i ∈ range l, gap b a i ^ 2) = 0 := by
  have he := sum_congr (s₁ := range l) (s₂ := range l) rfl
    (fun i hi => square_line α β (x i a) (x i b) (x i c) (h i (mem_range.mp hi)))
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_sub_distrib,sum_sub_distrib,← radius_cast,← radius_cast,← radius_cast,hb.symm,hc.symm] at he
  simpa [gap] using he.symm

lemma minor_exists {l a b c : ℕ} (hl : 256 ≤ l) (ha : a ∈ shell l) (hb : b ∈ shell l)
    (hc : c ∈ shell l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i < l, ∃ j < l, minor a b c i j ≠ 0 := by
  have he : ¬ ∀ i < l, x i a = x i b := fun he => hab (shell_inj hl ha hb he)
  push Not at he
  obtain ⟨i,hi,hu⟩ := he
  let α := gap b a i
  let β := gap c a i
  have hp : α ≠ 0 := by unfold α gap; omega
  by_contra! h
  have hs (j : ℕ) (hj : j < l) : α*gap c a j = β*gap b a j := sub_eq_zero.mp (h i hi j hj)
  have hh : β ≠ 0 := by
    intro hz
    apply hac
    apply shell_inj hl ha hc
    intro j hj
    have := (mul_eq_zero.mp (by simpa [hz] using hs j hj : α*gap c a j = 0)).resolve_left hp
    unfold gap at this
    omega
  have hr : β-α ≠ 0 := by
    intro hz
    apply hbc
    apply shell_inj hl hb hc
    intro j hj
    have he := hs j hj
    rw [sub_eq_zero.mp hz] at he
    have := mul_left_cancel₀ hp he
    unfold gap at this
    omega
  have hq : 0 < ∑ j ∈ range l, gap b a j ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_range.mpr hi,sq_pos_of_ne_zero hp⟩
  exact mul_ne_zero (mul_ne_zero hh hr) hq.ne'
    (sphere_line ((selected hl).common _ ha _ hb).2 ((selected hl).common _ ha _ hc).2 α β hs)

lemma minor_transfer {l a b c p q r i j : ℕ}
    (h₁ : aligned l a p b q) (h₂ : aligned l a p c r) (hi : i < l) (hj : j < l) :
    minor a b c i j = minor p q r i j := by
  have h (u v : ℕ) (ha : aligned l a p u v) (t : ℕ) (ht : t < l) :
      gap u a t = -gap v p t := by
    have := ha t ht
    unfold gap
    omega
  unfold minor
  rw [h _ _ h₁ i hi,h _ _ h₁ j hj,h _ _ h₂ i hi,h _ _ h₂ j hj]
  ring

end Erdos749.Shear
