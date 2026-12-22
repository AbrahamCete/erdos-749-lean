import Erdos749.GlacierCross
import Erdos749.Windows

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Transfer harmonic inequalities on [H,HL) to the positive Hankel form.
Shifting the entire kernel by 2H loses only a bounded endpoint charge.
-/

lemma width_upper (H : ℕ) (hL : 1 ≤ L) :
    Angular.width H (H*L) ≤ log (L:ℝ) := by
  have hh : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl : (0:ℝ) < L := by linarith
  have ht := log_le_log (pt_pos (H*L))
    (show pt (H*L) ≤ pt H * L by unfold pt; push_cast; linarith)
  rw [Real.log_mul (pt_pos _).ne' hl.ne'] at ht
  unfold Angular.width
  linarith only [ht]

lemma initial (f : ℕ → ℝ) (hf : ∀ s, f s ≤ 1) (H : ℕ) :
    ∑ s ∈ range H, f s * (1/den (2*H+s)) ≤ 1 := by
  have hp := den_pos (2*H)
  have he : ∑ s ∈ range H, f s * (1/den (2*H+s)) ≤
      ∑ _ ∈ range H, 1/den (2*H) := by
    refine sum_le_sum fun s _ => ?_
    exact (mul_le_of_le_one_left (one_div_nonneg.mpr (den_pos _).le) (hf s)).trans
      (one_div_le_one_div_of_le hp (by unfold den; gcongr; omega))
  refine he.trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hp]
  unfold den
  push_cast
  linarith

lemma shift_loss (hH : 1 ≤ H) (hL : 1 ≤ L) :
    ∑ s ∈ Ico H (H*L), (1 / den s - 1 / den (2*H+s)) ≤ log 3 + 3 := by
  have h := Nat.le_mul_of_pos_right H hL
  have he : ∑ s ∈ Ico H (H*L), 1 / den s ≤ log (L:ℝ) + 1 := by
    rw [sum_Ico_eq_sub _ h]
    have hh := width_upper H hL
    unfold Angular.width at hh
    linarith only [harmonic_le (H*L),harmonic_ge H,hh]
  have hs : log (L:ℝ) - (log 3 + 1) ≤ ∑ s ∈ range (H*L), 1 / den (2*H+s) := by
    exact (span_lower hH hL).trans (span_le _ _)
  rw [sum_sub_distrib,sum_Ico_eq_sub (fun s => 1 / den (2*H+s)) h]
  have hu := initial (fun _ => 1) (fun _ => le_rfl) H
  simp only [one_mul] at hu
  linarith only [he,hs,hu]

lemma credit (hd : 0 ≤ δ) (h : Coverage δ A H (H*L)) (hH : 1 ≤ H) (hL : 1 ≤ L) :
    δ * log (L:ℝ) - (δ * (log 3 + 2) + 1) ≤ Erdos749.window (A+A) H (H*L) := by
  let w := fun i => 1 / den (2*H+i)
  have hw (i) : 0 ≤ w i := one_div_nonneg.mpr (den_pos _).le
  have hm : Antitone w := by
    intro i j hij
    exact one_div_le_one_div_of_le (den_pos _)
      (add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add_left hij _)) _)
  have hu (n) (hn : n ≤ H*L) :
      δ * n ≤ δ * H + ∑ s ∈ range n, hit (A+A) s := by
    rw [sum_hit]
    rcases le_total H n with hl|hl
    · exact (h n hl hn).trans (le_add_of_nonneg_left (by positivity))
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hd).trans
        (le_add_of_nonneg_right (preCount_nn _ _))
  have hh := partial_weights _ _ hw hm hu
  have hs : log (L:ℝ) - (log 3 + 1) ≤ ∑ i ∈ range (H*L), w i :=
    (span_lower hH hL).trans (span_le _ _)
  have ht : δ * H * w 0 ≤ δ := by
    rw [show w 0 = 1 / den (2*H) by simp [w],← mul_div_assoc,mul_one, div_le_iff₀ (den_pos _)]
    exact mul_le_mul_of_nonneg_left (by unfold den; push_cast; linarith) hd
  have h₀ : ∑ i ∈ range H, hit (A+A) i * w i ≤ 1 :=
    initial _ (by intro i; unfold hit; split <;> norm_num) _
  have he : ∑ i ∈ Ico H (H*L), hit (A+A) i * w i ≤ Erdos749.window (A+A) H (H*L) := by
    refine sum_le_sum fun i _ => ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (den_pos _) (by unfold den; gcongr; omega)) (hit_nn _ _)
  rw [sum_Ico_eq_sub _ (Nat.le_mul_of_pos_right H hL)] at he
  linarith only [hh,mul_le_mul_of_nonneg_left hs hd,ht,h₀,he]

end Erdos749.Glacier
