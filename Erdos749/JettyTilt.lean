import Erdos749.JettyMenu

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

variable {b₀ B : ℝ}

def toll (n a : ℕ) := (purse n:ℝ)^5 / (2:ℝ)^(a/5000)

def charge (n a : ℕ) := (purse n:ℝ)^9 / (2:ℝ)^(a/5000)

lemma charge_nonneg (n a : ℕ) : 0 ≤ charge n a := by unfold charge;positivity

lemma toll_bound (h : Ready n L B) (hF : earlier L F n)
    (ha : a ≤ (lane n).width) {W : Finset (Word (lane n).width)}
    (hw : W ∈ options F n a b) :
    demand (lane n).width W ≤ toll n a := by
  apply max_le
  · have hh : (1:ℝ) ≤ purse n := by exact_mod_cast purse_one n
    unfold toll
    exact (one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(a/5000))
      (pow_le_pow_right₀ (by norm_num) (by omega))).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ hh) (by positivity))
  · unfold toll
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he := Nat.mul_le_mul_right (2^(a/5000)) (option_cost h hF hw)
    rw [mul_assoc, ← pow_add] at he
    exact_mod_cast he.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega :
        (lane n).width-a+a/5000 ≤ (lane n).width)))

lemma total_toll (h : Ready n L B) (hB : 0 < B) (hk : k ≤ purse n^3) (a : ℕ) :
    2*(k:ℝ)*(32*(B*toll n a)) ≤ charge n a := by
  have hh : (k:ℝ) ≤ (purse n:ℝ)^3 := by exact_mod_cast hk
  unfold toll charge
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = k * (64 * B) * (purse n:ℝ)^5 := by ring
    _ ≤ (purse n:ℝ)^3 * purse n * (purse n:ℝ)^5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hh h.cost (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

def firstTilt (n : ℕ) := log (lane n).width / 2

lemma first_tilt (h : Ready n L B) :
    exp (firstTilt n) * charge n 0 ≤ (lane n).width := by
  have he : (0:ℝ) < (lane n).width := by linarith [h.width]
  have hs : ((purse n:ℝ)^9)^2 ≤ (lane n).width := by
    rw [← pow_mul]
    exact_mod_cast h.reserve (by decide)
  rw [firstTilt,exp_half,exp_log he,charge]
  norm_num only [Nat.zero_div,pow_zero,div_one]
  exact (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hs) (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt he.le)

def laterTilt (a : ℕ) := (a:ℝ)/40000

lemma tilt_price (h : Ready n L B) (ha : radius n ≤ a) :
    4*(bits n * 9) ≤ a/5000 ∧ a ≤ 10000*(a/5000) := by
  have h0 := h.late
  have he : 10^8 * (epoch n+1) ≤ a := by
    apply le_trans _ ha
    unfold radius
    rw [show 4 = 3+1 by decide,pow_succ]
    exact Nat.mul_le_mul_right _ (h0.trans ((Nat.le_succ _).trans
      (Nat.le_self_pow (by decide) _)))
  unfold bits
  omega

lemma later_tilt (h : Ready n L B) (ha : radius n ≤ a) :
    exp (laterTilt a) * charge n a ≤ (lane n).width := by
  obtain ⟨hl,hu⟩ := tilt_price h ha
  have he : laterTilt a ≤ ((a/5000:ℕ):ℝ)/4 := by
    have hh : (a:ℝ) ≤ 10000*((a/5000:ℕ):ℝ) := by exact_mod_cast hu
    unfold laterTilt
    linarith
  have hh := exp_low _ _ hl
  rw [pow_mul] at hh
  refine le_trans ?_ h.width
  rw [charge, ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  unfold purse
  push_cast
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity)).trans hh

lemma later_pos {a n : ℕ} (h : radius n ≤ a) : 0 < laterTilt a := by
  have : 0 < a := lt_of_lt_of_le (by unfold radius;positivity) h
  unfold laterTilt
  positivity

end Erdos749.Jetty
