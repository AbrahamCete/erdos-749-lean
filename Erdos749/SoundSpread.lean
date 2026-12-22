import Erdos749.SoundStencil

/-! Sum the one-sided incidence costs from the shorter height.
In particular the total over all shorter heights is geometric. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}

lemma staircase (w : ℕ) :
    (∑ v ∈ range (w+1), (2:ℝ)^(v/2)) ≤ 4*2^(w/2) := by
  induction w using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [sum_range_succ]
  | more w ih _ =>
    rw [sum_range_succ,sum_range_succ,Nat.add_div_right _ (by decide),pow_succ]
    have hh : (2:ℝ)^((w+1)/2) ≤ 2^(w/2+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hh
    linarith

lemma stock_slice (L : Finset I) (u v : ℕ) :
    #((stockade L u).filter fun z => z.1=v) ≤ #L*2^v := by
  conv_rhs => rhs; rw [← card_range (2^v)]
  rw [← card_product]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨w,i,x⟩ hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨_,hi,hx⟩ := mem_stockade.mp hz
    simp only at he
    exact mem_product.mpr ⟨hi,mem_range.mpr (he ▸ hx)⟩
  · intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

lemma stock_size (L : Finset I) (u : ℕ) :
    #(stockade L u) ≤ (u+1)*#L*2^u := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_product,card_range,card_range,mul_assoc]

lemma plot_count (v : ℕ) :
    #((bar (plot L u r t Z O V)).filter fun z => z.2.1=v) ≤ (#L*66)*(#L*2^v) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (stock_slice L u v))
  refine card_le_mul_card_image_of_maps_to (f:=Prod.snd) ?_ _ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_plot.mp (in_bar.mp ha).1).2.1,he⟩
  · intro y _
    refine le_trans ?_ (plot_in (L:=L) (u:=u) (r:=r) (t:=t) (Z:=Z) (O:=O) (V:=V) y)
    apply card_le_card
    intro z hz
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    exact at_head.mpr ⟨(in_bar.mp (mem_filter.mp ha).1).1,he⟩

lemma slope (a v : ℕ) :
    (2:ℝ)^v * pitch a v ≤ 2 * a * 2^(v/2) := by
  rw [pitch,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2:ℝ)^(v/2+v/2+1)*a := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity)
    _ = _ := by rw [pow_succ,pow_add]; ring

def bulk (a n : ℕ) := 528*n^2*a^2

lemma plot_charge (hw : ∀ v ∈ V, v ≤ w) :
    charge (toss M a h) (bar (plot L u r t Z O V)) ≤
      (bulk a #L : ℝ) * (2:ℝ)^(w/2) / 2^(u/2) := by
  let G := bar (plot L u r t Z O V)
  let D := toss M a h
  let C : ℝ := ((#L:ℝ)*66) * #L * pitch a u * (2*a)
  have hc : 0 ≤ C := by unfold C pitch; positivity
  have hh : ∀ z ∈ G, z.2.1 ∈ range (w+1) := by
    rintro ⟨x,y⟩ hz
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (hw _ (plot_ends (in_bar.mp hz).1).2.2.2.1))
  rw [charge,← sum_fiberwise_of_maps_to hh]
  calc
    _ ≤ ∑ v ∈ range (w+1), C * (2:ℝ)^(v/2) := by
      apply sum_le_sum
      intro v _
      let B := G.filter fun z => z.2.1=v
      have hb : ∀ z ∈ B, D.p z.1 * D.p z.2 ≤ pitch a u * pitch a v := by
        rintro ⟨x,y⟩ hz
        obtain ⟨ha,he⟩ := mem_filter.mp hz
        have hx := (plot_ends (in_bar.mp ha).1).1
        exact mul_le_mul (show freq a x.1 ≤ pitch a u by rw [hx]; exact prob_le ..)
          (show freq a y.1 ≤ pitch a v by rw [← he]; exact prob_le ..)
          (D.pos _) (pitch_nn ..)
      refine (sum_le_card_nsmul _ _ _ hb).trans ?_
      rw [nsmul_eq_mul]
      have hB : (#B : ℝ) ≤ (#L*66)*((#L:ℝ)*2^v) := by exact_mod_cast plot_count v
      refine (mul_le_mul_of_nonneg_right hB (mul_nonneg (pitch_nn ..) (pitch_nn ..))).trans ?_
      have hs := mul_le_mul_of_nonneg_left (slope a v)
        (show 0 ≤ ((#L:ℝ)*66) * #L * pitch a u by unfold pitch; positivity)
      unfold C
      linarith
    _ ≤ C * (4*2^(w/2)) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (staircase _) hc
    _ = _ := by unfold C pitch bulk; push_cast; ring

end Erdos749.Sound
