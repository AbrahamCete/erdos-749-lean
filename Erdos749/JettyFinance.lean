import Erdos749.JettyWinners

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

structure Ready (n L : ℕ) (B : ℝ) : Prop where
  old : Mature n
  holds : radius n ≤ purse n
  ample : (lane n).width ≤ 2^(lane n).bump
  cost : 64*B ≤ purse n
  cash : L ≤ purse n

lemma ready (L : ℕ) (B : ℝ) : ∀ᶠ n in atTop, Ready n L B := by
  obtain ⟨v,hv⟩ := exists_nat_gt (64*B)
  filter_upwards [mature, purse_dominates 1 4, bump_ok,
    purse_high.eventually (eventually_ge_atTop v),
    purse_high.eventually (eventually_ge_atTop L)] with n hm hh ha hc hl
  exact ⟨hm,by simpa [radius] using hh,ha,hv.le.trans (by exact_mod_cast hc),hl⟩

namespace Ready
variable (h : Ready n L B)
include h

lemma late : 10^8 ≤ epoch n := by
  exact le_trans (by norm_num [room] : 10^8 ≤ room 0) h.old.first

lemma span_le : epoch n + 1 ≤ purse n :=
  le_trans (Nat.le_self_pow (by decide : 4 ≠ 0) _) h.holds

lemma big : 10^8 ≤ purse n := h.late.trans ((Nat.le_succ _).trans h.span_le)

lemma rich : 1024 ≤ purse n := by have := h.big;omega

set_option exponentiation.threshold 1024 in
lemma reserve {r : ℕ} (hr : r ≤ 800) : purse n ^ r ≤ (lane n).width :=
  (Nat.pow_le_pow_right (purse_pos n) hr).trans h.old.width_reserve

lemma funds : purse n ≤ (lane n).width :=
  by simpa using h.reserve (by decide : 1 ≤ 800)

lemma enough : 10^8 ≤ (lane n).width := h.big.trans h.funds

lemma width : 1 ≤ ((lane n).width:ℝ) := by
  exact_mod_cast (by have := h.enough;omega : 1 ≤ (lane n).width)

omit h in
lemma width_le (n : ℕ) : (lane n).width ≤ n := by
  have ha := (lane n).left
  have hb := (lane n).right
  unfold Lane.width
  omega

lemma scale (hp : 0 < k) (hk : k ≤ purse n) (hB : 0 < B) :
    Scale (lane n) (flock n k) B :=
  flock_scale h.old (by have := h.rich;omega) hp hk h.ample (by
    linarith [h.cost, (show (purse n:ℝ) ≤ (lane n).width by exact_mod_cast h.funds)])

lemma cost_le : 64*B ≤ (2:ℝ)^(lane n).bump := by
  exact h.cost.trans (by exact_mod_cast h.funds.trans h.ample)

lemma logarithm : Real.log (lane n).width ≤ (epoch n:ℝ)+1 :=
  le_trans (Real.log_le_log (by linarith [h.width]) (by exact_mod_cast width_le n)) h.old.log_upper

lemma log_pos : 0 < Real.log (lane n).width := by
  have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
  linarith [h.old.log_lower]

lemma close : n ≤ (lane n).width * purse n := by
  have he := h.old.tax_bound
  have hp := h.old.width_lower
  unfold tax at he
  exact (pitch_lower n).le.trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega : band n + 25 ≤ bits n)))

lemma cheap : 1000*(epoch n + 10) ≤ (lane n).width := by
  have hh := h.span_le
  have hs := h.rich
  have hw := h.reserve (by decide : 2 ≤ 800)
  nlinarith

lemma margin : 64 * radius n ≤ (lane n).width := by
  have he := h.holds
  have hs := h.rich
  have hw := h.reserve (by decide : 2 ≤ 800)
  nlinarith

end Ready

end Erdos749.Jetty
