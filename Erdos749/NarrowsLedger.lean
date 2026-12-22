import Erdos749.NarrowsFar

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (desk n).width)}

set_option exponentiation.threshold 2048

namespace Ready
variable (h : Ready n K L B)
include h

lemma log_cash : log (desk n).width ≤ (purse n:ℝ) :=
  h.logarithm.trans (by exact_mod_cast h.holds)

lemma small {r : ℕ} (hr : r ≤ 999) :
    (purse n:ℝ)^r ≤ tempo (desk n).width := by
  apply (le_div_iff₀ h.log_pos).mpr
  apply (mul_le_mul_of_nonneg_left h.log_cash (by positivity)).trans
  rw [← pow_succ]
  exact_mod_cast h.reserve (by omega : r+1 ≤ 1000)

lemma unit : 1 ≤ tempo (desk n).width := by simpa using h.small (by decide : 0 ≤ 999)

lemma clock_pos : 0 < tempo (desk n).width := zero_lt_one.trans_le h.unit

end Ready

def levy (L : ℕ) (b₀ : ℝ) := (1+20*(16*b₀)) * (128*L)
def base (L : ℕ) (b₀ : ℝ) := 36*L*(2048*(8*L+1)) + levy L b₀

lemma levy_nonneg (L : ℕ) (hb : 0 < b₀) : 0 ≤ levy L b₀ := by unfold levy; positivity

lemma base_nonneg (L : ℕ) (hb : 0 < b₀) : 0 ≤ base L b₀ := by unfold base levy; positivity

lemma self_price (h : Ready n K L B) (C : ℕ) :
    ((coverCap C n * (4*(16*K*run n)) : ℕ) : ℝ) ≤
      (4096*C*K)*tempo (desk n).width := by
  rw [coverCap,run_eq]
  push_cast
  have hh : (copies n:ℝ) ≤ purse n := by exact_mod_cast copies_le h.old
  calc
    _ ≤ 2*(purse n:ℝ)*(2*(purse n:ℝ)*(16*(C*purse n)))*(4*(16*K*(purse n:ℝ)^700)) := by
      gcongr
    _ = (4096*C*K)*(purse n:ℝ)^703 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.small (by decide)) (by positivity)

lemma charge_traffic (h : Ready n K L B) (hh : Result A F C L b₀ (F n))
    (sn : Start n) (hl : l ∈ patrol F L n)
    (hb : 0 < b₀) {X : ℝ} (hx : log (desk n).width * (clash n l:ℝ) ≤ tilt n l * X)
    (z : Word n) :
    ((traffic A (F l) (F n) z).card:ℝ) ≤ levy L b₀ * tempo (desk n).width * X := by
  obtain ⟨ht,sl,hr⟩ := patrol_mem.mp hl
  apply (Nat.cast_le.mpr (traffic_bound h.old ht sl sn hr (F n) z)).trans
  push_cast
  apply (mul_le_mul_of_nonneg_right (hh.watch l hl _) (by positivity)).trans
  have hw : (clash n l:ℝ) / tilt n l ≤ X / log (desk n).width :=
    (div_le_div_iff₀ (tilt_pos h l) h.log_pos).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left hw
    (mul_nonneg (levy_nonneg L hb) (Nat.cast_nonneg (α:=ℝ) (desk n).width))
  simp only [levy,toll,tempo,div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma adjacent (h : Ready n K L B) (hh : Result A F C L b₀ (F n))
    (sn : Start n) (hl : l ∈ patrol F L n) (hb : 0 < b₀) (he : l+run l=n)
    (z : Word n) :
    ((traffic A (F l) (F n) z).card:ℝ) ≤ levy L b₀ * tempo (desk n).width * 2 := by
  apply charge_traffic h hh sn hl hb _ z
  rw [free h.old (patrol_mem.mp hl).2.1 he,tilt,ite_eq_left he,Nat.cast_one,mul_one]
  exact (div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)).symm.le

lemma separated (h : Ready n K L B) (hh : Result A F C L b₀ (F n))
    (sn : Start n) (hl : l ∈ patrol F L n) (hb : 0 < b₀) (he : l+run l≠n)
    (z : Word n) :
    ((traffic A (F l) (F n) z).card:ℝ) * (purse n:ℝ)^430 ≤
      levy L b₀ * tempo (desk n).width := by
  have hp : (0:ℝ) < purse n := by exact_mod_cast purse_pos n
  apply (le_div_iff₀ (by positivity : 0 < (purse n:ℝ)^430)).mp
  rw [← mul_one_div]
  apply charge_traffic h hh sn hl hb _ z
  rw [tilt,ite_eq_right he,mul_one_div,le_div_iff₀ (by positivity)]
  have he : log (desk n).width * (clash n l:ℝ) ≤ (purse n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul h.log_cash (by exact_mod_cast clash_small n l) (by positivity) hp.le
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast purse_pos n) (by decide)

end Erdos749.Narrows
