import Erdos749.TorrentTail

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Read the certificate on every logarithmic range from H to H L.
The parameters H and L are independent, with L at most H.  In
particular, increasing multiplicities are forced before the *quadratic*
horizon; there is no appeal to repetitions at arbitrarily remote sums.
-/

def fee (δ B : ℝ) := 2 * δ * (log 3 + 1) + δ + √(2 * B)

lemma root_count (hc : GlobalCap A B) (N : ℕ) :
    preCount A N ≤ √(2*B) * √(N:ℝ) := by
  have hb := hc.nn
  exact (le_sqrt_of_sq_le (preCount_sq hc N)).trans_eq (Real.sqrt_mul (by positivity) _)

lemma span_lower (hH : 1 ≤ H) (hL : 1 ≤ L) :
    log (L:ℝ) - (log 3 + 1) ≤ span H (H*L) := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < H := by linarith
  have hq : (0:ℝ) < L := by linarith
  have hx : log (pt (2*H)) ≤ log (3 * (H:ℝ)) :=
    log_le_log (pt_pos _) (by unfold pt; push_cast; linarith)
  have hy : log ((H:ℝ) * L) ≤ log (pt (2*H+H*L)) :=
    log_le_log (by positivity) (by unfold pt; push_cast; linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at hx
  rw [Real.log_mul hp.ne' hq.ne'] at hy
  unfold span
  linarith only [hx,hy]

lemma fee_bound (hd : 0 ≤ δ) (hH : 1 ≤ H) (hl : L ≤ H) (hc : GlobalCap A B) :
    (2 * δ * H + preCount A (H*L)) / den (2*H) ≤ δ + √(2*B) := by
  have he : √((↑(H*L)):ℝ) ≤ H := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact_mod_cast (show H*L ≤ H^2 by rw [sq]; exact Nat.mul_le_mul_left H hl)
  have hx := (root_count hc (H*L)).trans (mul_le_mul_of_nonneg_left he (sqrt_nonneg _))
  rw [div_le_iff₀ (den_pos _), den]
  push_cast
  linarith only [hx,hd,sqrt_nonneg (2*B),mul_nonneg (sqrt_nonneg (2*B)) (Nat.cast_nonneg H)]

theorem rate (hd : 0 ≤ δ) (hH : 1 ≤ H) (hL : 1 ≤ L) (hl : L ≤ H)
    (hc : GlobalCap A B) :
    2 * δ * log (L:ℝ) - fee δ B ≤ pressure δ A H (H*L) := by
  unfold fee pressure
  linarith only [mul_le_mul_of_nonneg_left (span_lower hH hL) hd, fee_bound hd hH hl hc]

theorem uniform (hd : 0 ≤ δ) (hH : 1 ≤ H) (hL : 1 ≤ L) (hl : L ≤ H)
    (hc : GlobalCap A B) (h : Coverage δ A H (H*L)) (hs : S ⊆ range H)
    {k : ℝ} (hk : 0 ≤ k) :
    max 0 (((2 * δ * log (L:ℝ) - fee δ B) / π - k) * S.card -
      √(2*B) * √(↑(H*L):ℝ)) ^ 2 ≤
        2 * B^2 * H * L * (hot (box A (H*L)) S k).card := by
  have hw := div_le_div_of_nonneg_right (rate hd hH hL hl hc) Real.pi_pos.le
  refine le_trans (pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl (sub_le_sub
    (mul_le_mul_of_nonneg_right (sub_le_sub hw (le_refl k)) (Nat.cast_nonneg S.card))
    (root_count hc (H*L)))) 2) ?_
  refine (certificate hd h hs hk (hc.box _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (preCount_sq hc _) hc.nn).trans_eq ?_
  push_cast
  ring

end Erdos749.Torrent
