import Erdos749.MarkedHeavy

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! A scale is cheap if the outer annulus adds at most P units of
vertex energy. We only need a positive proportion of cheap scales. -/

def width (x : ℕ) := 4*x^2
def cutoff (P : ℝ) (x : ℕ) := P^9 / (x:ℝ)

structure Block (a : Coin) (H : Seq) (K P : ℝ) (B x : ℕ) : Prop extends Spec a H K where
  scale : 0 < x
  large : 20 ≤ P
  dom : K ≤ P
  gap : B ≤ x^2
  old : budget a.p B * P^8 ≤ x
  few : budget H (width x) * P^8 ≤ (x:ℝ)^2
  cheap : en (width x) a.p - en B a.p ≤ P

variable {a : Coin} {H : Seq} {K P : ℝ} {B x : ℕ}

namespace Block

variable (b : Block a H K P B x)
include b

lemma xpos : (0:ℝ) < x := by exact_mod_cast b.scale
lemma ppos : 0 < P := by linarith only [b.large]
lemma pone : 1 ≤ P := by linarith only [b.large]
lemma sub : B ≤ width x := by unfold width; have := b.gap; omega
lemma full : budget a.p (width x) ≤ P*x :=
  (b.toSpec.mass x).trans (mul_le_mul_of_nonneg_right b.dom b.xpos.le)

lemma opp (i : ℕ) : (x:ℝ) ≤ 2*P*budget (part a i) (2*x^2) := by
  have hm : 2*x^2 ≤ width x := by unfold width; omega
  have hh := b.toSpec.parity i (x^2)
  rw [Nat.cast_pow] at hh
  have ha := (budget_mono a.pos hm).trans b.full
  have hp : 0 ≤ budget (part a i) (2*x^2) := sum_nonneg fun _ _ => part_pos _ _ _
  have hx : 2 ≤ P^8 := (by linarith only [b.large] : (2:ℝ) ≤ P).trans
    (le_self_pow₀ b.pone (by decide))
  have hz : 0 ≤ budget H (width x) := sum_nonneg fun _ _ => b.pos _
  apply le_of_mul_le_mul_right _ b.xpos
  linarith only [hh,mul_le_mul_of_nonneg_left ha hp,b.few,
    budget_mono b.pos hm,mul_le_mul_of_nonneg_left hx hz]

lemma crowded : budget (heavy a (cutoff P x)) (width x) * P^8 ≤ 2*x := by
  have hx := b.xpos
  have hp := b.ppos
  have hc : 0 < cutoff P x := by unfold cutoff; positivity
  calc
    _ ≤ (budget a.p B + P / cutoff P x)*P^8 := by
      exact mul_le_mul_of_nonneg_right ((heavy_budget a hc b.sub).trans
        (add_le_add_right (div_le_div_of_nonneg_right b.cheap hc.le) _)) (by positivity)
    _ = budget a.p B * P^8 + x := by unfold cutoff; field_simp
    _ ≤ _ := by linarith only [b.old]

lemma rare : ((bad a (cutoff P x) (width x)).card:ℝ) * P^7 ≤ 8*(x:ℝ)^2 := by
  have hp := b.ppos
  have hh : 0 ≤ budget (heavy a (cutoff P x)) (width x) :=
    sum_nonneg fun _ _ => heavy_pos _ _ _
  have hx := b.xpos
  have h1 := mul_le_mul_of_nonneg_right (b.toSpec.bad_count (cutoff P x) (width x))
    (pow_nonneg hp.le 8)
  have h2 := mul_le_mul_of_nonneg_left b.full (mul_nonneg hh (pow_nonneg hp.le 8))
  have h3 := mul_le_mul_of_nonneg_right b.crowded (mul_nonneg hp.le hx.le)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h1,h2,h3,b.few,mul_le_mul_of_nonneg_right b.pone (sq_nonneg (x:ℝ))]

lemma lost {T : Finset ℕ} (ht : T ⊆ Ico B (width x))
    (hc : T.card ≤ (bad a (cutoff P x) (width x)).card) :
    (∑ j ∈ T, a.p j) * (8*P) ≤ x := by
  have hp := b.ppos
  have hu : ∑ j ∈ T, a.p j ^ 2 ≤ P := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _) ?_
    rw [sum_Ico_eq_sub _ b.sub]
    exact b.cheap
  have h1 := (cauchy T a.p).trans (mul_le_mul (Nat.cast_le.mpr hc) hu
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have h2 : (512:ℝ) ≤ P^4 := by
    exact (by norm_num : (512:ℝ) ≤ 20^4).trans (pow_le_pow_left₀ (by norm_num) b.large 4)
  apply le_of_sq_le_sq _ b.xpos.le
  apply le_of_mul_le_mul_right _ (pow_pos hp 4)
  linarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg hp.le 6),
    b.rare,mul_le_mul_of_nonneg_left h2 (sq_nonneg (x:ℝ))]

end Block

end Erdos749.Moment.Marked
