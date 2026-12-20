import Erdos749.LocalizeBudget

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! The two-by-two limiting eigenvalues at mean two are one and
four. Keep a little slack by working just below that mean. -/

variable {a : Coin} {X Y S T U B : V} {n i : ℕ} {δ : ℝ}

def leftOver (a : Coin) (n : ℕ) (B U : V) :=
  ∑ i ∈ B with Disjoint U (duo n i), a.prob n i

lemma left_pos (a : Coin) (n B U) : 0 ≤ leftOver a n B U :=
  sum_nonneg fun _ _ => a.prob_pos _ _

lemma left_le (a : Coin) (n B U) : leftOver a n B U ≤ ∑ i ∈ B, a.prob n i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => a.prob_pos _ _

lemma Frame.left_ge (h : Frame n S B) (ha : ∀ i, a.p i ≤ δ^2) (hc : U.card ≤ 3) :
    (∑ i ∈ B, a.prob n i) - 6*δ^2 ≤ leftOver a n B U := by
  let R := B.filter fun i => ¬ Disjoint U (duo n i)
  have he : R ⊆ U ∪ U.image (n - ·) := by
    intro i hi
    obtain ⟨hb,hh⟩ := mem_filter.mp hi
    have := (slot _ _).mp (h.sub hb)
    simp only [duo,disjoint_insert_right,disjoint_singleton_right] at hh
    by_cases hz : i ∈ U
    · exact mem_union_left _ hz
    · exact mem_union_right _ (mem_image.mpr
        ⟨n-i,by tauto,Nat.sub_sub_self (by omega)⟩)
  have hr : (R.card:ℝ) ≤ 6 := by
    have := (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add (le_refl _) card_image_le))
    exact_mod_cast show R.card ≤ 6 by omega
  have hh : ∑ i ∈ R, a.prob n i ≤ 6*δ^2 := by
    refine le_trans (sum_le_card_nsmul _ _ (δ^2) (fun i _ =>
      (mul_le_of_le_one_right (a.pos i) (a.bound (n-i))).trans (ha i))) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have hb : leftOver a n B U + (∑ i ∈ R, a.prob n i) = ∑ i ∈ B, a.prob n i :=
    sum_filter_add_sum_filter_not _ _ _
  linarith only [hh,hb]

lemma reindex (a : Coin) (n S B) (f : M) :
    pay n S B (fun i U => f U * a.prob n i) =
      ∑ U ∈ three S, f U * leftOver a n B U := by
  have he (i) : three (S \ duo n i) = (three S).filter fun U => Disjoint U (duo n i) := by
    ext U
    rw [mem_filter,in_three,in_three]
    constructor
    · exact fun ⟨h,hc⟩ => ⟨⟨h.trans sdiff_subset,hc⟩,Disjoint.mono_left h sdiff_disjoint⟩
    · exact fun ⟨⟨h,hc⟩,hd⟩ => ⟨fun _ hi => mem_sdiff.mpr ⟨h hi,disjoint_left.mp hd hi⟩,hc⟩
  simp only [pay,he,leftOver,Finset.mul_sum,sum_filter]
  rw [sum_comm]
  simp only [mul_ite,mul_zero]

def pairBudget (S : V) (f : M) :=
  ∑ U ∈ three S, if U.card ≤ 1 then 0 else f U

lemma highCost {τ : ℝ} (S : V) (hp : 0 < δ) (hτ : 0 ≤ τ)
    (hu : ∑ i ∈ B, a.prob n i ≤ 2-64*δ-τ) {f : M} (hf : short S f) :
    pay n S B (fun i U => high δ U * (a.prob n i * f U)) +
      2*(1+δ) * pairBudget S f ≤ (4-50*δ-τ)*∑ U ∈ three S, f U := by
  have he : (fun i U => high δ U * (a.prob n i * f U)) =
      (fun i U => high δ U * f U * a.prob n i) := by ext; ring
  rw [he,reindex a n S B (fun U => high δ U*f U),pairBudget,Finset.mul_sum,
    Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  have hb := (left_le a n B U).trans hu
  have hd := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+δ by linarith)
  unfold high
  split
  · rw [mul_zero,add_zero,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hd,hp,sq_nonneg δ,hτ,mul_nonneg hp.le hτ]) (hf.1 U)
  · rw [mul_right_comm,← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hd,hp,sq_nonneg δ,hτ,mul_nonneg hp.le hτ]) (hf.1 U)

lemma Frame.lowCost (h : Frame n S B) (ha : ∀ i, a.p i ≤ δ^2)
    (hp : 0 < δ) (hd : δ ≤ 1/512) (hu : 2-128*δ ≤ ∑ i ∈ B, a.prob n i)
    {f : M} (hf : short S f) :
    (1-140*δ)* (∑ U ∈ three S, f U) ≤
      pay n S B (fun i U => low δ U * (a.prob n i * f U)) - pairBudget S f := by
  have he : (fun i U => low δ U * (a.prob n i * f U)) =
      (fun i U => low δ U * f U * a.prob n i) := by ext; ring
  rw [he,reindex a n S B (fun U => low δ U*f U),pairBudget,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun U hU => ?_
  have hb : 2-129*δ ≤ leftOver a n B U := by
    linarith only [hu,h.left_ge ha (in_three.mp hU).2,mul_le_mul_of_nonneg_left hd hp.le,hp]
  have hw := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-δ by linarith)
  unfold low
  split
  · rw [sub_zero,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hw,hp,sq_nonneg δ]) (hf.1 U)
  · rw [mul_right_comm,← sub_one_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hw,hp,sq_nonneg δ]) (hf.1 U)

end Erdos749.Moment.Localize
