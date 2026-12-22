import Erdos749.ShoalTariff

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {b₀ B : ℝ}

structure Ready (n K L : ℕ) (B : ℝ) : Prop where
  old : Mature n
  holds : epoch n + 1 ≤ purse n
  ample : (lane n).width ≤ 2^(lane n).bump
  cost : 64*B ≤ purse n
  cash : 32*K*L ≤ purse n

lemma ready (K L : ℕ) (B : ℝ) : ∀ᶠ n in atTop, Ready n K L B := by
  obtain ⟨v,hv⟩ := exists_nat_gt (64*B)
  filter_upwards [mature, purse_dominates 1 1, bump_ok,
    purse_high.eventually (eventually_ge_atTop v),
    purse_high.eventually (eventually_ge_atTop (32*K*L))] with n hm hh ha hc hl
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
lemma reserve {r : ℕ} (hr : r ≤ 1000) : purse n ^ r ≤ (lane n).width :=
  (Nat.pow_le_pow_right (purse_pos n) hr).trans h.old.width_reserve

lemma funds : purse n ≤ (lane n).width :=
  by simpa using h.reserve (by decide : 1 ≤ 1000)

lemma enough : 10^8 ≤ (lane n).width := h.big.trans h.funds

lemma width : 1 ≤ ((lane n).width:ℝ) := by
  exact_mod_cast (by have := h.enough;omega : 1 ≤ (lane n).width)

omit h in
lemma width_le (n : ℕ) : (lane n).width ≤ n := by
  have ha := (lane n).left
  have hb := (lane n).right
  unfold Lane.width
  omega

lemma cost_le : 64*B ≤ (2:ℝ)^(lane n).bump := by
  exact h.cost.trans (by exact_mod_cast h.funds.trans h.ample)

lemma logarithm : Real.log (lane n).width ≤ (epoch n:ℝ)+1 :=
  le_trans (Real.log_le_log (by linarith [h.width]) (by exact_mod_cast width_le n)) h.old.log_upper

lemma log_pos : 0 < Real.log (lane n).width := by
  have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
  linarith [h.old.log_lower]

lemma cheap : 1000*(epoch n + 10) ≤ (lane n).width := by
  have hh := h.span_le
  have hs := h.rich
  have hw := h.reserve (by decide : 2 ≤ 1000)
  nlinarith

end Ready

lemma scale (h : Ready n K L B) (hB : 0 < B) : Scale (lane n) (copies n) B :=
  ⟨h.old.low_pos,h.old.thin,h.old.lag_cost,h.ample,copies_pos n,
    (copies_le h.old).trans (h.funds.trans h.ample),by linarith [h.cost_le]⟩

lemma office_routine (h : Ready n K L B) (hs : Scale (lane n) k B) :
    Routine (lane n) (office n) := by
  refine ⟨le_trans (local_number _) ?_,fun _ hw => local_sizes h.old hs hw⟩
  exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;omega)

end Erdos749.Shoal
