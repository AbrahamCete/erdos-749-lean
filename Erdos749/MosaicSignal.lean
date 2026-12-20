import Erdos749.MosaicCost

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! A Lipschitz bound in the state-dependent intensities. -/

variable {a : Coin} {δ σ b x y : ℝ} {T X : V} {n i j m R : ℕ}

lemma mul_gap {x y u v A B C D : ℝ} (ha : |x| ≤ A) (hb : |v| ≤ B)
    (hc : |x-y| ≤ C) (hd : |u-v| ≤ D) : |x*u-y*v| ≤ A*D+C*B := by
  rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc))

lemma pow_gap (hx : |x| ≤ 2) (hy : |y| ≤ 2) (he : |x-y| ≤ b) (j : ℕ) :
    |x^j-y^j| ≤ 4^j*b := by
  have hb := (abs_nonneg _).trans he
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    have hv : |y^j| ≤ (4:ℝ)^j := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    rw [pow_succ',pow_succ',pow_succ' (4:ℝ)]
    apply (mul_gap hx hv he ih).trans
    linarith only [mul_nonneg (by positivity : 0 ≤ (4:ℝ)^j) hb]

lemma ratio_gap (hx : |x| ≤ 2) (hy : |y| ≤ 2) (he : |x-y| ≤ b) (m) :
    |ratio m x - ratio m y| ≤ 1024*b := by
  have hb := (abs_nonneg _).trans he
  apply (alt_bound (f := fun j => rate m j * x^j)
    (g := fun j => rate m j * y^j) (by positivity : 0 ≤ 256*b) ?_).trans_eq (by ring)
  intro j hj
  rw [← mul_sub,abs_mul,abs_of_nonneg (rate_le _ _).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (rate_le _ _).2).trans
  apply (pow_gap hx hy he j).trans
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj).trans
    (by norm_num)) hb

def order (T : V) (j : ℕ) := 5*T.card + j
def amt (R : ℕ) (σ : ℝ) (m : ℕ) := (64:ℝ)^m * loss R σ
def signal (a : Coin) (T X : V) (n j : ℕ) := load a X n ^ j * factors a T X

lemma amt_nonneg (R) (hs : 0 < σ) (m) : 0 ≤ amt R σ m :=
  mul_nonneg (by positivity) (loss_pos _ hs).le

lemma amt_succ (R σ m) : amt R σ (m+1) = 64 * amt R σ m := by
  rw [amt,amt,pow_succ];ring

lemma amt_le (R) (hs : 0 < σ) (h : i ≤ j) : amt R σ i ≤ amt R σ j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (loss_pos _ hs).le

lemma signal_bound (h : Sparse a δ σ) (T X n j) :
    |signal a T X n j| ≤ 64 ^ order T j := by
  rw [signal,abs_mul,abs_pow,abs_of_nonneg (load_bounds a X n).1,order,add_comm,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (load_bounds a X n).1
    ((h.load_bound X n).trans (by norm_num : (2:ℝ) ≤ 64)) j)
    ((factors_bound h _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    (abs_nonneg _) (by positivity)

lemma signal_change (h : Sparse a δ σ) (hc : (extend n i X).card ≤ R)
    (hl : loss R σ ≤ 1) (hr : ∀ m ∈ T, r (extend n i X) m = r X m) (k j : ℕ) :
    |signal a T X k j - signal a T (extend n i X) k j| ≤ amt R σ (order T j) := by
  let Y := extend n i X
  have h₀ (Z m) : |load a Z m| ≤ 2 := by
    rw [abs_of_nonneg (load_bounds a Z m).1]
    exact h.load_bound Z m
  have hz := loss_pos R h.size_pos
  induction T using Finset.induction_on with
  | empty =>
    simp only [signal,factors,prod_empty,mul_one,order,card_empty,mul_zero,zero_add,amt]
    induction j with
    | zero => simp [hz.le]
    | succ j ih =>
      have hv : |load a Y k ^ j| ≤ (64:ℝ)^j := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((h₀ _ _).trans (by norm_num)) _
      rw [pow_succ',pow_succ',pow_succ' (64:ℝ)]
      apply (mul_gap (h₀ _ _) hv (h.load_change hc hl k) ih).trans
      linarith only [mul_nonneg (by positivity : 0 ≤ (64:ℝ)^j) hz.le]
  | @insert m T hm ih =>
    have hg := ih (fun t ht => hr t (mem_insert_of_mem ht))
    have he (Z) : signal a (insert m T) Z k j =
        ratio (r Z m) (load a Z m) * signal a T Z k j := by
      rw [signal,signal,factors,factors,prod_insert hm];ring
    rw [he,he,hr m (mem_insert_self _ _)]
    apply (mul_gap (ratio_bound _ (load_bounds a X m).1 (h.load_bound X m))
      (signal_bound h T Y k j) (ratio_gap (h₀ X m) (h₀ Y m) (h.load_change hc hl m) _) hg).trans
    rw [show order (insert m T) j = order T j + 5 by
      unfold order;rw [card_insert_of_notMem hm];omega,amt,amt,pow_add]
    linarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 64^order T j) hz.le]

end Erdos749.Moment.Mosaic
