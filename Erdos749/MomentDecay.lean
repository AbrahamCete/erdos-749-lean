import Erdos749.Angular

/-!
A finite-difference obstruction used in the dual of the count law LP.
A polynomial of degree < d cannot decrease by a factor three for 3d
steps. Use the coordinates 6^j 3^n |Δ^j f(n)| in both directions.
-/

open Finset
noncomputable section
namespace Erdos749.Moment

def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, n => f n
  | j+1, f, n => diff j f n - diff j f (n+1)

lemma diff_after (j : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    diff (j+1) f n = diff j (fun a => f a - f (a+1)) n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [diff, ih, ih, diff]

lemma diff_add (j : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    diff j (fun a => f a + g a) n = diff j f n + diff j g n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [diff, ih, ih, diff, diff]; ring

lemma diff_scale (j : ℕ) (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    diff j (fun a => c * f a) n = c * diff j f n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [diff, ih, ih, diff]; ring

lemma diff_rev {G j n : ℕ} (f : ℕ → ℝ) (h : j+n ≤ G) :
    diff j (fun i => f (G-i)) n = (-1:ℝ)^j * diff j f (G-(j+n)) := by
  induction j generalizing n with
  | zero => simp [diff]
  | succ j ih =>
    rw [diff, ih (by omega), ih (by omega), diff, pow_succ]
    rw [show G-(j+n) = G-(j.succ+n)+1 by omega,
      show G-(j+(n+1)) = G-(j.succ+n) by omega]
    ring

variable {f : ℕ → ℝ} {d m : ℕ}

def weight (f : ℕ → ℝ) (j n : ℕ) := 6^j * 3^n * |diff j f n|

lemma step_forward (f : ℕ → ℝ) (j n : ℕ) :
    weight f (j+1) n ≤ 6 * weight f j n + 2 * weight f j (n+1) := by
  unfold weight
  rw [diff, pow_succ, pow_succ (3:ℝ)]
  have he : |diff j f n - diff j f (n+1)| ≤ |diff j f n| + |diff j f (n+1)| := by
    simpa [sub_eq_add_neg] using abs_add_le (diff j f n) (-diff j f (n+1))
  linarith only [mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (6:ℝ)^j * 3^n)]

lemma step_backward (f : ℕ → ℝ) (j n : ℕ) :
    6 * weight f j n ≤ weight f (j+1) n + 2 * weight f j (n+1) := by
  unfold weight
  rw [diff, pow_succ, pow_succ (3:ℝ)]
  have he := abs_add_le (diff j f n - diff j f (n+1)) (diff j f (n+1))
  rw [sub_add_cancel] at he
  linarith only [mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (6:ℝ)^j * 3^n)]

lemma weight_up (hr : ∀ i < m, 3 * |f (i+1)| ≤ |f i|) {j n : ℕ} (h : j+n ≤ m) :
    weight f j n ≤ 8^j * |f 0| := by
  induction j generalizing n with
  | zero =>
    simp only [weight, diff, pow_zero, one_mul]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      linarith only [ih (by omega),
        mul_le_mul_of_nonneg_left (hr n (by omega)) (by positivity : 0 ≤ (3:ℝ)^n)]
  | succ j ih =>
    rw [pow_succ]
    linarith only [step_forward f j n, ih (n := n) (by omega), ih (n := n+1) (by omega)]

lemma weight_down (hzero : ∀ n, d+n ≤ m → diff d f n = 0)
    (hr : ∀ i < m, 3 * |f (i+1)| ≤ |f i|) {k j n : ℕ} (hj : j ≤ d) (h : j+n+k ≤ m) :
    2^k * weight f j n ≤ 8^(d-1) * |f 0| := by
  induction k generalizing j n with
  | zero =>
    rw [pow_zero, one_mul]
    rcases eq_or_lt_of_le hj with rfl | hh
    · rw [weight, hzero n (by omega), abs_zero, mul_zero]; positivity
    · exact (weight_up hr (by omega)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _))
  | succ k ih =>
    rcases eq_or_lt_of_le hj with rfl | hh
    · rw [weight, hzero n (by omega), abs_zero, mul_zero, mul_zero]; positivity
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (step_backward f j n)
      (by positivity : 0 ≤ (2:ℝ)^k), ih (j := j+1) (n := n) (by omega) (by omega),
      ih (j := j) (n := n+1) hj (by omega)]

theorem no_decay (hd : 0 < d) (hzero : ∀ n, d+n ≤ 3*d → diff d f n = 0)
    (h0 : f 0 ≠ 0) (hr : ∀ i < 3*d, 3 * |f (i+1)| ≤ |f i|) : False := by
  have hw := weight_down hzero hr (j := 0) (n := 0) (k := 3*d) (by omega) (by omega)
  simp only [weight, diff, pow_zero, one_mul, pow_mul] at hw
  norm_num at hw
  exact (not_le_of_gt (mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 8) (by omega : d-1 < d))
    (abs_pos.mpr h0))) hw

end Erdos749.Moment
