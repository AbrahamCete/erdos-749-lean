import Erdos749.JettyBroker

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

variable {A : ℕ → ℕ}

namespace Ready
variable (h : Ready n L B)
include h

lemma saving :
    (lane n).width * epoch n ≤ 2^66 * n * (band n + 65)^2 := by
  have hw : epoch n ≤ 2^(band n+65)*(band n+65)^2 := (tier_lt _).le
  have hp := (pitch_mul h.old.first).le.trans (epoch_le h.old.positive)
  have he : 2^(band n+65) = 2^(band n+24) * 2^41 := by
    rw [← pow_add]
  calc
    _ ≤ 2^25*pitch n*(2^(band n+65)*(band n+65)^2) := Nat.mul_le_mul Mature.width_upper hw
    _ = 2^66*(pitch n*2^(band n+24))*(band n+65)^2 := by rw [he];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)

lemma epoch_cost : (epoch n:ℝ) ≤ 2*log n := by
  have he : log (lane n).width ≤ log n :=
    log_le_log (by linarith [h.width]) (by exact_mod_cast width_le n)
  linarith [h.old.log_lower]

lemma large_log : 0 < log n := by
  have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
  linarith [h.epoch_cost]

lemma label_cost : (band n:ℝ)+65 ≤ 4*log (log n) := by
  have he : 2^(band n+64) ≤ epoch n := by
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (band n + 64)^2)).trans
      (tier_fits h.old.first)
  have ht : (2:ℝ)^(band n+64) ≤ 2*log n :=
    le_trans (by exact_mod_cast he) h.epoch_cost
  have hln := h.large_log
  have hw := log_le_log (by positivity) ht
  rw [log_mul (by norm_num) hln.ne',log_pow] at hw
  push_cast at hw
  nlinarith [log_two_gt_d9,log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) (band n)]

lemma saving_real :
    ((lane n).width:ℝ) * epoch n ≤ 2^70 * n * (log (log n))^2 := by
  have he : ((lane n).width:ℝ) * epoch n ≤ 2^66 * n * ((band n:ℝ)+65)^2 :=
    by exact_mod_cast h.saving
  apply he.trans
  have hh := pow_le_pow_left₀ (by positivity) h.label_cost 2
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 66) (Nat.cast_nonneg n))).trans_eq (by ring)

theorem improve : tempo (lane n).width ≤ 2^73 * refined n := by
  have h1 : log n ≤ 2*epoch n := by
    have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
    linarith [h.old.log_upper]
  have h2 : log n ≤ 4*log (lane n).width := by linarith [h.old.log_lower]
  have h3 := h.large_log
  rw [tempo,refined, ← mul_div_assoc,div_le_div_iff₀ h.log_pos (by positivity)]
  calc
    _ ≤ (lane n).width * ((2*(epoch n:ℝ))*(4*log (lane n).width)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3.le (by positivity)) (by positivity)
    _ = (lane n).width * (epoch n:ℝ) * (8*log (lane n).width) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h.saving_real
      (by linarith [h.log_pos] : 0 ≤ 8*log (lane n).width)).trans_eq (by ring)

end Ready

end Erdos749.Jetty
