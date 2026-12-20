import Erdos749.MosaicSignal
import Erdos749.MosaicTest

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! Normalized reference values. The absolute error is measured
relative to the full prescribed inclusion mass, even when many
centres in the background are already saturated. -/

variable {X Y S T F : V} {n i j m R L : ℕ} {a : Coin} {δ σ : ℝ}

def weight (a : Coin) (X : V) := wt a X * mass X
def ideal (a : Coin) (T X : V) (n j : ℕ) :=
  wt a X * bumped X n j * signal a T X n j
def main (a : Coin) (T X : V) := weight a X * factors a T X

lemma weight_nonneg (a : Coin) (X) : 0 ≤ weight a X :=
  mul_nonneg (wt_pos a X) (mass_bounds X).1

lemma weight_up (hx : X ⊆ Y) {b : ℝ} (he : wt a Y ≤ wt a X * b) :
    weight a Y ≤ b*weight a X := by
  apply (mul_le_mul he (mass_mono hx) (mass_bounds Y).1 ((wt_pos _ _).trans he)).trans_eq
  unfold weight;ring

lemma bump_le (a : Coin) (X n j) : wt a X * bumped X n j ≤ weight a X :=
  mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mass_bounds _).1 (rate_le _ _).2) (wt_pos a X)

lemma ideal_bound (h : Sparse a δ σ) (T X n j) :
    |ideal a T X n j| ≤ 64 ^ order T j * weight a X := by
  rw [ideal,abs_mul,abs_of_nonneg (mul_nonneg (wt_pos a X) (bumped_bounds _ _ _).1),mul_comm]
  exact mul_le_mul (signal_bound h _ _ _ _) (bump_le _ _ _ _)
    (mul_nonneg (wt_pos a X) (bumped_bounds _ _ _).1) (by positivity)

lemma ideal_zero (a : Coin) (T X n) : ideal a T X n 0 = main a T X := by
  rw [ideal,bumped_zero,signal,pow_zero,one_mul,main,weight]

lemma main_bound (h : Sparse a δ σ) (T X) :
    |main a T X| ≤ 64 ^ order T 0 * weight a X :=
  (ideal_zero a T X 0) ▸ ideal_bound h T X 0 0

def expect (a : Coin) (T X : V) (n j i : ℕ) :=
  a.prob n i * impact X (extend n i X) n * (wt a X * bumped X n (j+1) * signal a T X n j)

lemma sum_expect (a : Coin) (T X n j) :
    (∑ i ∈ slots n, expect a T X n j i) = ideal a T X n (j+1) := by
  unfold expect
  rw [← Finset.sum_mul,ideal,signal,signal,pow_succ]
  unfold load
  ring

lemma expect_eq (a : Coin) (T : V) (hi : i ∈ slots n) (hu : i ∉ X) (hv : n-i ∉ X) (j) :
    expect a T X n j i =
      wt a (extend n i X) * bumped (extend n i X) n j * signal a T X n j := by
  have hh : i ∉ hits n X := fun g => hu (mem_filter.mp g).2.1
  rw [expect,extend_wt a hi hu hv,bump_change (grow _ _ _) (extend_r hi hh)]
  ring

lemma exchange (a : Coin) (X : V) (hn : n ∉ T) :
    alt (ideal a T X n) = main a (insert n T) X := by
  have he : ideal a T X n = fun j =>
      main a T X * (rate (r X n) j * load a X n ^ j) := by
    ext j
    rw [ideal,main,bumped,weight,signal]
    ring
  rw [he,alt_const,main,main,factors,factors,prod_insert hn,ratio]
  ring

lemma expect_bound (h : Sparse a δ σ) (T X n j i) :
    |expect a T X n j i| ≤ a.prob n i * (64 ^ order T j * weight a X) := by
  have hs := (impact_bounds (grow X n i) n)
  have he := mul_nonneg (wt_pos a X) (bumped_bounds X n (j+1)).1
  rw [expect,abs_mul,abs_of_nonneg (mul_nonneg (a.prob_pos _ _) hs.1),abs_mul,abs_of_nonneg he]
  exact mul_le_mul (mul_le_of_le_one_right (a.prob_pos _ _) hs.2)
    ((mul_le_mul (bump_le a X n (j+1)) (signal_bound h T X n j)
      (abs_nonneg _) (weight_nonneg a X)).trans_eq (mul_comm _ _)) (mul_nonneg he (abs_nonneg _)) (a.prob_pos _ _)

lemma expect_close (h : Sparse a δ σ) (hc : (extend n i X).card ≤ R)
    (hl : loss R σ ≤ 1) (hn : n ∉ T) (hi : i ∈ slots n) (hb : i ∉ banned T X n) (j) :
    |ideal a T (extend n i X) n j - expect a T X n j i| ≤
      amt R σ (order T j) * weight a (extend n i X) := by
  obtain ⟨hu,hv⟩ := fresh_ends hi hb
  have he := signal_change h hc hl (fresh_targets hn hi hb).2 n j
  rw [expect_eq a _ hi (away_old hu) (away_old hv),ideal,← mul_sub,abs_mul,
    abs_of_nonneg (mul_nonneg (wt_pos a _) (bumped_bounds _ _ _).1),abs_sub_comm,mul_comm]
  exact mul_le_mul he (bump_le _ _ _ _) (mul_nonneg (wt_pos a _) (bumped_bounds _ _ _).1)
    (amt_nonneg _ h.size_pos _)

lemma trial_bound {z u w v : ℝ} (hv : v ≤ 1) (hw : 0 ≤ w)
    (hz : |z-u| ≤ 64^m * v * w) (hu : |u| ≤ 64^m * w) :
    |z| ≤ 2*64^m * w := by
  have he := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ (64:ℝ)^m) hv) hw
  linarith only [he,hz,hu,abs_sub_abs_le_abs_sub z u]

end Erdos749.Moment.Mosaic
