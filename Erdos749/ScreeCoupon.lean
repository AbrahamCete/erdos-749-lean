import Erdos749.ScreeTail

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}


variable {A : Set ℕ} {α β δ η : ℝ}
/-- Unit cost at a cut if a square-root number of labels suffices.
Above that threshold charge the squared reciprocal expansion. -/
def coupon (G : Finset ℕ) (n i : ℕ) : ℝ :=
  min 1 ((2:ℝ)^n / (2^i * labels G i))

def meter (G : Finset ℕ) (n : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ i ∈ I, coupon G n i ^ 2

lemma labels_mono (h : F ⊆ G) (i : ℕ) : labels F i ≤ labels G i := by
  obtain ⟨p,Y,hp,hY,he⟩ := labels_spec G i
  exact ((labels_le (hp.subset h) hY).trans (card_le_card (image_subset_image h))).trans_eq he

lemma coupon_nn (G : Finset ℕ) (n i : ℕ) : 0 ≤ coupon G n i :=
  le_min (by norm_num) (by positivity)

lemma coupon_le (ha : 0 < α) (h : F ⊆ G) (hs : α*2^n ≤ F.card) (i : ℕ) :
    α * coupon G n i ≤ yield F i := by
  have hf : F.Nonempty := card_pos.mp (by exact_mod_cast
    (show (0:ℝ) < F.card from (by positivity : 0 < α*2^n).trans_le hs))
  have hl : (0:ℝ) < labels F i := by exact_mod_cast labels_pos hf i
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right ..) ha.le) ?_
  rw [← mul_div_assoc,yield,mul_comm (2^i)]
  exact div_le_div₀ (by positivity) hs (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (labels_mono h i)) (by positivity))

lemma rebate_point (ha : 0 < α) (h : F ⊆ G) (hs : α*2^n ≤ F.card) (i : ℕ) :
    α^2 * (coupon G n i)^2 ≤ (max 0 (yield F i - fee F i))^2 + 2 * α * fee F i := by
  have hh : α*coupon G n i - fee F i ≤ max 0 (yield F i-fee F i) :=
    (sub_le_sub_right (coupon_le ha h hs i) _).trans (le_max_right ..)
  have hc : α*coupon G n i ≤ α := mul_le_of_le_one_right ha.le (min_le_left ..)
  have hb : 0 ≤ fee F i := by unfold fee; positivity
  have hz : 0 ≤ α*coupon G n i := mul_nonneg ha.le (coupon_nn ..)
  linarith only [sq_nonneg (α*coupon G n i - max 0 (yield F i-fee F i)),
    mul_le_mul_of_nonneg_left hh hz,mul_le_mul_of_nonneg_right hc hb]

variable {I : Finset ℕ}

lemma price_low (hl : ∀ i ∈ I, u ≤ i) :
    ∑ i ∈ I, (1:ℝ)/2^i ≤ 2/2^u := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul]
  simpa only [one_div,inv_mul_eq_div] using tails hl

lemma price_high (ha : 0 < α) (hs : α*2^n ≤ F.card) (hu : ∀ i ∈ I, i+u ≤ n) :
    ∑ i ∈ I, (2:ℝ)*2^i/F.card ≤ 4/(α*2^u) := by
  have he : ∑ i ∈ I, (2:ℝ)*2^i/F.card ≤
      (2/(α*2^u)) * ∑ i ∈ I, (2:ℝ)^i/2^(n-u) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hh : u ≤ n := by have := hu i hi;omega
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hs) (le_of_eq ?_)
    rw [div_mul_div_comm,mul_assoc,← pow_add,Nat.add_sub_of_le hh]
  refine he.trans ((mul_le_mul_of_nonneg_left (climb (I:=I)
    (a:=n-u) (fun i hi => by have := hu i hi;omega)) (by positivity)).trans_eq ?_)
  ring

end Erdos749.Scree
