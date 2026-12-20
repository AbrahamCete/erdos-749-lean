import Erdos749.CrownFreight

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def toll (a : Coin) (W : V) := ∑ Y ∈ W.powerset, shadow a Y (W \ Y)

lemma toll_nn (a : Coin) (W : V) : 0 ≤ toll a W := sum_nonneg fun _ _ => shadow_nn a _ _

lemma toll_bound (hp : ∀ i, a.p i ≤ σ) (hx : X.card = 12) : toll a X ≤ 10^17*σ^2 := by
  have hh (Y : V) (_ : Y ∈ X.powerset) :
      shadow a Y (X \ Y) ≤ 10^13*σ^2 := by
    by_cases hc : Y.card = 6
    · have he (I) (hi : I ∈ common Y (X \ Y)) : wt a I ≤ σ^2 :=
        pair_wt a hp (common_iff.mp hi).1.two
      apply (sum_le_card_nsmul _ _ _ he).trans
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (card_filter_le _ _).trans (tags_count hc.le)) (sq_nonneg _)
    have he : common Y (X \ Y) = ∅ :=
      eq_empty_of_forall_notMem fun _ hi => hc (common_iff.mp hi).1.six
    rw [shadow,weightSum,he,sum_empty]
    positivity
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul,card_powerset,hx]
  norm_num
  linarith only [sq_nonneg σ]

def stitch (a : Coin) (X Y : V) :=
  if clear X Y ∧ X.card = 6 ∧ Y.card = 6 then wt a (X ∪ Y) * toll a (X ∪ Y) else 0

lemma toll_sum (a : Coin) (hc : Disjoint X Y) (hx : X.card = 6) :
    toll a (X ∪ Y) =
      (∑ T ∈ splits X Y, shadow a T ((X ∪ Y) \ T)) + 2*shadow a X Y := by
  have he : Y ≠ X := by
    rintro rfl
    simp at hc
    rw [hc,card_empty] at hx
    contradiction
  have h1 : X ∈ (X ∪ Y).powerset := mem_powerset.mpr subset_union_left
  have h2 : Y ∈ (X ∪ Y).powerset.erase X := mem_erase.mpr ⟨he,mem_powerset.mpr subset_union_right⟩
  rw [toll,← sum_erase_add _ _ h1,← sum_erase_add _ _ h2,
    union_sdiff_cancel_right hc,union_sdiff_cancel_left hc,shadow_sym a Y X,splits]
  ring

lemma stitch_eq (a : Coin) (X Y : V) :
    stitch a X Y = 2*(wt a X*wt a Y*shadow a X Y) + spill a X Y - 2*lost a X Y := by
  by_cases hh : clear X Y ∧ X.card = 6 ∧ Y.card = 6
  · have he : wt a (X ∪ Y) = wt a X * wt a Y := prod_union hh.1.1
    rw [stitch,spill,lost,ite_eq_left hh,ite_eq_left hh,ite_eq_left hh.1,
      toll_sum a hh.1.1 hh.2.1,he]
    ring
  rw [stitch,spill,lost,ite_eq_right hh,ite_eq_right hh]
  split
  next hc =>
    have he : common X Y = ∅ := eq_empty_of_forall_notMem fun _ hi =>
      hh ⟨hc,(common_iff.mp hi).1.six,(common_iff.mp hi).2.six⟩
    simp [shadow,weightSum,he]
  ring

lemma quadratic_cost {f : V → V → ℝ} (a : Coin) (N : ℕ) (b : M)
    (hf : ∀ X Y, 0 ≤ f X Y) (hs : ∀ X Y, f X Y = f Y X)
    (he : ∀ X ∈ six N, ∑ Y ∈ six N, f X Y ≤ γ*wt a X) :
    |∑ X ∈ six N, ∑ Y ∈ six N, b X*b Y*f X Y| ≤ γ*norm2 a (six N) b := by
  have hh := two_rows hf he (fun Y hy => show ∑ X ∈ six N, f X Y ≤ γ*wt a Y by
    simpa only [hs Y] using he Y hy) b b 1
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (show ∑ X ∈ six N, ∑ Y ∈ six N, |b X*b Y| * f X Y ≤
      γ*norm2 a (six N) b by linarith only [hh])
  refine sum_le_sum fun X _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  rw [abs_mul,abs_of_nonneg (hf X Y)]

end Erdos749.Moment.Crown
