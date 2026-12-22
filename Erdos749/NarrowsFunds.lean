import Erdos749.NarrowsOffice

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

lemma Mature.dw_pos (h : Mature n) : 0 < (desk n).a :=
  (Mature.lo_pos (n:=n)).trans_le h.low_mask

lemma Mature.dw_log (h : Mature n) : (epoch n:ℝ)/2 ≤ log (desk n).width := by
  apply h.log_lower.trans
  have hp := h.width_lower
  have := pitch_pos n
  exact log_le_log (by exact_mod_cast (show 0 < (lane n).width by norm_num at hp;omega))
    (by exact_mod_cast (show (lane n).width ≤ (desk n).width by
      rw [Lane.width,Lane.width,h.low,high_def,desk_high];exact Nat.add_le_add_right h.low_mask _))

lemma dw_bump : ∀ᶠ n in atTop, (desk n).width ≤ 2^(desk n).bump := by
  filter_upwards [mature, low_high.eventually
    (eventually_step 1 (2^25) (by decide : 0 < 128))] with n hn hh
  rw [pow_one,hn.low] at hh
  apply (hn.dw_max.trans (Nat.mul_le_mul_left _ (by omega : pitch n ≤ 8*pitch n + 1))).trans
  exact hh.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hn.low_mask))

variable {b₀ B : ℝ}

structure Ready (n K L : ℕ) (B : ℝ) : Prop where
  old : Mature n
  holds : epoch n + 1 ≤ purse n
  ample : (desk n).width ≤ 2^(desk n).bump
  cost : 64*B ≤ purse n
  cash : 2^18*K*L ≤ purse n

lemma ready (K L : ℕ) (B : ℝ) : ∀ᶠ n in atTop, Ready n K L B := by
  obtain ⟨v,hv⟩ := exists_nat_gt (64*B)
  filter_upwards [mature, purse_dominates 1 1, dw_bump,
    purse_high.eventually (eventually_ge_atTop v),
    purse_high.eventually (eventually_ge_atTop (2^18*K*L))] with n hm hh ha hc hl
  exact ⟨hm,by simpa using hh,ha,hv.le.trans (by exact_mod_cast hc),hl⟩

namespace Ready
variable (h : Ready n K L B)
include h

lemma late : 10^8 ≤ epoch n := by
  exact le_trans (by norm_num [room] : 10^8 ≤ room 0) h.old.first

lemma span_le : epoch n + 1 ≤ purse n :=
  h.holds

lemma big : 10^8 ≤ purse n := h.late.trans ((Nat.le_succ _).trans h.span_le)

lemma rich : 1024 ≤ purse n := by have := h.big;omega

set_option exponentiation.threshold 2048 in
lemma reserve {r : ℕ} (hr : r ≤ 1000) : purse n ^ r ≤ (desk n).width :=
  (Nat.pow_le_pow_right (purse_pos n) hr).trans h.old.dw_reserve

lemma funds : purse n ≤ (desk n).width :=
  by simpa using h.reserve (by decide : 1 ≤ 1000)

lemma enough : 10^8 ≤ (desk n).width := h.big.trans h.funds

lemma width : 1 ≤ ((desk n).width:ℝ) := by
  exact_mod_cast (by have := h.enough;omega : 1 ≤ (desk n).width)

omit h in
lemma width_le (n : ℕ) : (desk n).width ≤ n := by
  have ha := (desk n).left
  have hb := (desk n).right
  unfold Lane.width
  omega

lemma cost_le : 64*B ≤ (2:ℝ)^(desk n).bump := by
  exact h.cost.trans (by exact_mod_cast h.funds.trans h.ample)

lemma logarithm : Real.log (desk n).width ≤ (epoch n:ℝ)+1 :=
  le_trans (Real.log_le_log (by linarith [h.width]) (by exact_mod_cast width_le n)) h.old.log_upper

lemma log_pos : 0 < Real.log (desk n).width := by
  have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
  linarith [h.old.dw_log]

lemma cheap : 1000*(epoch n + 10) ≤ (desk n).width := by
  have hh := h.span_le
  have hs := h.rich
  have hw := h.reserve (by decide : 2 ≤ 1000)
  nlinarith

end Ready

lemma scale (h : Ready n K L B) (hB : 0 < B) : Scale (desk n) (copies n) B :=
  ⟨h.old.dw_pos,h.old.dw_thin,h.old.dw_cost,h.ample,copies_pos n,
    (copies_le h.old).trans (h.funds.trans h.ample),by linarith [h.cost_le]⟩

lemma office_routine (h : Ready n K L B) (hs : Scale (desk n) k B) :
    Routine (desk n) (office n) := by
  refine ⟨le_trans (local_number _) ?_,fun _ hw => local_sizes hs hw⟩
  exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;omega)

end Erdos749.Narrows
