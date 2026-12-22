import Erdos749.GlacierScale

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Spend the *existing* angular cap-five certificate as an extra lower
bound on the sum kernel under larger caps. The price is applied away
from diagonals only, so it admits an eventual cap of nine as well as
eight. No numerical optimization is used.
-/

variable {τ : ℝ}

def Price (A : Set ℕ) (τ : ℝ) :=
  ∀ s, (∀ a ∈ A, a+a ≠ s) → 101/100 * τ * (sumRep A s - (4:ℝ)) ≤ 1

def diagonalFee (B τ : ℝ) := 2 + 101/100*τ*B^2

lemma nine (h : GlobalCap A 9) : Price A (25/101) := by
  intro s hs
  obtain ⟨k,hk⟩ := even_away hs
  have hh : sumRep A s ≤ 9 := by exact_mod_cast h s
  have ht : (sumRep A s:ℝ) ≤ 8 := by exact_mod_cast (show sumRep A s ≤ 8 by omega)
  linarith only [ht]

lemma any (A : Set ℕ) : Price A 0 := by simp [Price]

lemma point_price (h : GlobalCap A B) (ht : 0 ≤ τ) (hp : Price A τ) (s : ℕ) :
    2 * hit (A+A) s + 101/100 * τ * penalty 2 (sumRep A s) ≤
      sumRep A s + diagonalFee B τ * exceptional A s := by
  have hu := h s
  have hh : 0 ≤ (sumRep A s:ℝ) := by positivity
  have he : hit (A+A) s ≤ 1 := by unfold hit; split <;> norm_num
  rw [exceptional]
  split
  next hd =>
    have hq : penalty 2 (sumRep A s) ≤ B^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ hh hu 2)
      rw [penalty]
      split
      next h =>
        have hg : (6:ℝ) ≤ sumRep A s := by exact_mod_cast h
        push_cast
        nlinarith only [hg]
      · positivity
    unfold diagonalFee
    linarith only [he,hh,mul_le_mul_of_nonneg_left hq ht]
  next hd =>
    push Not at hd
    have hc := hp s hd
    rw [penalty]
    split
    next hx =>
      have hg : (6:ℝ) ≤ sumRep A s := by exact_mod_cast hx
      push_cast
      linarith only [he,mul_le_mul_of_nonneg_right hc (by linarith only [hg] :
        0 ≤ (sumRep A s:ℝ) - 2)]
    · by_cases hm : s ∈ A+A
      · obtain ⟨k,hk⟩ := even_away hd
        have hn := sumRep_pos.mpr hm
        have hr : (2:ℝ) ≤ sumRep A s := by exact_mod_cast (show 2 ≤ sumRep A s by omega)
        linarith only [he,hr]
      · rw [hit,ite_eq_right hm]
        linarith only [hh]

lemma diagonal_sum (h : GlobalCap A B) (hH : 1 ≤ H) (hl : L ≤ H) :
    ∑ s ∈ Ico H (H*L), exceptional A s / den s ≤ √(2*B) := by
  let D := (box A (H*L)).image (fun x => x+x)
  have he : ∑ s ∈ Ico H (H*L), exceptional A s / den s ≤
      ∑ s ∈ Ico H (H*L), (if s ∈ D then (1:ℝ) else 0) / H := by
    refine sum_le_sum fun s hs => ?_
    have ht := mem_Ico.mp hs
    have hh : (0:ℝ) < H := by positivity
    exact div_le_div₀ (by split <;> norm_num) (by
      unfold exceptional
      split
      next hm =>
        obtain ⟨a,ha,hh⟩ := hm
        rw [ite_eq_left (show s ∈ D from mem_image.mpr
          ⟨a,mem_box.mpr ⟨by omega,ha⟩,hh⟩)]
      · split <;> norm_num)
      hh (by unfold den; exact_mod_cast (by omega : H ≤ s+2))
  refine he.trans ?_
  rw [← sum_div,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (by positivity)]
  have hs : √(↑(H*L):ℝ) ≤ H := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact_mod_cast (show H*L ≤ H^2 by rw [sq]; exact Nat.mul_le_mul_left H hl)
  refine le_trans ?_ ((root_count h _).trans (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)))
  exact Nat.cast_le.mpr ((card_le_card (show (Ico H (H*L)).filter (· ∈ D) ⊆ D from
    fun _ h => (mem_filter.mp h).2)).trans card_image_le)

end Erdos749.Glacier
