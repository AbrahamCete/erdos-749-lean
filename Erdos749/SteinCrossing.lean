import Erdos749.MomentDecay

/-! A weak Stein sign throughout [1,30d] forces a degree < d test to vanish. -/

open Finset
noncomputable section
namespace Erdos749.Moment

def rate (d : ℕ) : ℝ := 9*d

theorem weak_crossing {d : ℕ} (hd : 0 < d) {q : ℕ → ℝ} (hz : ∀ i, diff d q i = 0)
    (h : ∀ n < 30*d, rate d * q (n+1) ≤ ((n:ℝ)+1) * q n) : ∀ i ≤ 3*d, q i = 0 := by
  have hl : 0 < rate d := by unfold rate; positivity
  have step (n : ℕ) (hn : n < 30*d) (hp : 0 ≤ q (n+1)) : 0 ≤ q n :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hl.le hp).trans (h n hn)) (by positivity)
  by_cases hs : 0 ≤ q (3*d)
  · have hp (n : ℕ) (hn : n ≤ 3*d) : 0 ≤ q n := by
      exact Nat.decreasingInduction (motive := fun k _ => 0 ≤ q k)
        (fun k _ ih => step k (by omega) ih) hs hn
    have h₀ : q 0 = 0 := by
      by_contra h₀
      apply no_decay hd (fun i _ => hz i) h₀
      intro i hi
      rw [abs_of_nonneg (hp _ (by omega)), abs_of_nonneg (hp _ hi.le)]
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
      have hu : 3*((i:ℝ)+1) ≤ rate d := by unfold rate; exact_mod_cast (show 3*(i+1) ≤ 9*d by omega)
      linarith only [mul_le_mul_of_nonneg_right hu (hp (i+1) (by omega)), h i (by omega)]
    intro i hi
    induction i with
    | zero => exact h₀
    | succ i ih =>
      apply le_antisymm _ (hp _ hi)
      apply le_of_mul_le_mul_left _ hl
      rw [mul_zero]
      simpa only [ih (by omega), mul_zero] using h i (by omega)
  · have hn (n : ℕ) (hb : 3*d ≤ n) (hu : n ≤ 30*d) : q n < 0 := by
      induction n, hb using Nat.le_induction with
      | base => exact lt_of_not_ge hs
      | succ n _ ih =>
        exact lt_of_not_ge fun hg => (not_lt_of_ge (mul_nonneg hl.le hg))
          ((h n (by omega)).trans_lt (mul_neg_of_pos_of_neg (by positivity) (ih (by omega))))
    exfalso
    apply no_decay (f := fun i => q (30*d-i)) hd
    · intro i hi
      rw [diff_rev q (by omega), hz, mul_zero]
    · exact (hn _ (by omega) (by omega)).ne
    · intro i hi
      let k := 30*d-(i+1)
      have hk : 27*d ≤ k := by unfold k; omega
      have hk' : k+1 = 30*d-i := by unfold k; omega
      have h₁ := hn k (by omega) (by omega)
      have h₂ := hn (k+1) (by omega) (by omega)
      change 3 * |q k| ≤ |q (30*d-i)|
      rw [← hk', abs_of_neg h₁, abs_of_neg h₂]
      have ht : 3*rate d ≤ (k:ℝ)+1 := by unfold rate; exact_mod_cast (show 3*(9*d) ≤ k+1 by omega)
      apply le_of_mul_le_mul_left _ hl
      linarith only [mul_le_mul_of_nonpos_right ht h₁.le, h k (by omega)]

theorem crossing {d : ℕ} (hd : 0 < d) {q : ℕ → ℝ} (hz : ∀ i, diff d q i = 0)
    (h : ∀ n < 30*d, rate d * q (n+1) < ((n:ℝ)+1) * q n) : False := by
  have he := weak_crossing hd hz fun n hn => (h n hn).le
  simpa [he 0 (by omega), he 1 (by omega)] using h 0 (by omega)

def fall (j n : ℕ) : ℝ := n.descFactorial j

lemma fall_step (j n : ℕ) : fall (j+1) (n+1) = ((n:ℝ)+1) * fall j n := by
  unfold fall
  rw [Nat.succ_descFactorial_succ]
  push_cast
  rfl

lemma fall_sub (j n : ℕ) : fall (j+1) n - fall (j+1) (n+1) = (-((j:ℝ)+1)) * fall j n := by
  rw [fall_step]
  by_cases h : j ≤ n
  · rw [fall, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, fall]
    ring
  · have h₀ : fall j n = 0 := by simp [fall, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < j)]
    have h₁ : fall (j+1) n = 0 := by
      rw [fall, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < j+1), Nat.cast_zero]
    rw [h₀, h₁]
    ring

lemma fall_vanish {d j : ℕ} (h : j < d) (n : ℕ) : diff d (fall j) n = 0 := by
  induction d generalizing j n with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero =>
      rw [diff_after]
      have hu : (fun a => fall 0 a - fall 0 (a+1)) = fun a => (0:ℝ)*fall 0 a := by
        funext a; simp [fall]
      rw [hu, diff_scale, zero_mul]
    | succ j =>
      rw [diff_after]
      simp_rw [fall_sub, diff_scale, ih (j := j) (by omega), mul_zero]

def sample (d n : ℕ) : Fin d → ℝ := fun i => fall i.val n

lemma vanishing {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (n : ℕ) :
    diff d (fun i => L (sample d i)) n = 0 := by
  have he (j n : ℕ) :
      diff j (fun i => L (sample d i)) n = L (fun k : Fin d => diff j (fall k.val) n) := by
    induction j generalizing n with
    | zero => rfl
    | succ j ih =>
      rw [diff, ih, ih, ← map_sub]; rfl
  rw [he, show (fun k : Fin d => diff d (fall k.val) n) = 0 from
    funext fun k => fall_vanish k.isLt n, map_zero]

end Erdos749.Moment
