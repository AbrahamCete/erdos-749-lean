import Erdos749.Tube

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
A fixed shift width costs a finite constant, independent of the set.
In the dual application H tends to infinity *after* the prefix limit.
-/

theorem large_comparison {d : Data} {g : ℕ} (h : d.Valid g) (H : ℕ) :
    ∃ T : ℕ, ∀ p q : Shift, p.2 < H → q.2 < H → shifted p = shifted q → T ≤ shifted p →
      lowEdge d p q ≤ carry (highEdge d) p q := by
  obtain ⟨δ,hd,hδ⟩ := profile_bound d
  obtain ⟨T,ht⟩ := exists_nat_gt ((H:ℝ)/δ)
  have he (z : Shift) (hz : z.2 < H) (hu : T ≤ shifted z) :
      |ratio z.1 (den (shifted z)) - 1| < δ := by
    have hu' : (T:ℝ) ≤ den (shifted z) := by
      unfold den; linarith [show (T:ℝ) ≤ shifted z by exact_mod_cast hu]
    have hn : den (shifted z) = den (total z.1) + z.2 := by
      unfold den shifted; push_cast; ring
    have hh := (div_lt_iff₀ hd).mp ht
    have hk : (z.2:ℝ) < H := by exact_mod_cast hz
    rw [abs_lt]
    unfold ratio
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (den_pos _)]
      linarith only [hn, hk, hh, mul_le_mul_of_nonneg_left hu' hd.le]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (den_pos _)]
      linarith [mul_pos (den_pos (shifted z)) hd, Nat.cast_nonneg (α := ℝ) z.2]
  refine ⟨T,?_⟩
  intro p q hp hq heq ht'
  have hb := hδ p.1 q.1 _ _ (he p hp ht') (he q hq (by omega))
  rw [← heq, scaled_profile] at hb
  exact le_of_not_gt fun hlt => by
    linarith only [(abs_lt.mp hb).1, margin h p.1 q.1, mul_neg_of_neg_of_pos
      (sub_neg.mpr hlt) (den_pos (shifted p))]

lemma compact_loss (k : Wide) (H T : ℕ) (hl : ∀ p q : Shift,
    p.2 < H → q.2 < H → shifted p = shifted q → T ≤ shifted p → k p q ≤ 0) :
    ∃ C : ℝ, ∀ F, blur F H k ≤ C := by
  let R := pairs (range T) ×ˢ range H
  let w (e : Shift × Shift) := max (k e.1 e.2) 0
  refine ⟨(∑ e ∈ R ×ˢ R, w e) / (H:ℝ)^2, ?_⟩
  intro F
  let S := pairs F ×ˢ range H
  have hm (p : Shift) (hp : p ∈ S) (ht : shifted p < T) : p ∈ R := by
    have hh : p.2 ∈ range H := (mem_product.mp hp).2
    unfold shifted total at ht
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩,hh⟩
  change collisions S shifted k / (H:ℝ)^2 ≤ _
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  let f (z : Shift × Shift) := if shifted z.1 = shifted z.2 then k z.1 z.2 else 0
  have he : collisions S shifted k = ∑ z ∈ S ×ˢ S, f z := by rw [sum_product]; rfl
  rw [he]
  refine le_trans (b := ∑ z ∈ S ×ˢ S, if z ∈ R ×ˢ R then w z else 0) ?_ ?_
  · refine sum_le_sum fun z hz => ?_
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have hw : 0 ≤ w z := le_max_right _ _
    unfold f
    split_ifs with he h' h'
    · exact le_max_left _ _
    · refine hl _ _ (mem_range.mp (mem_product.mp hp).2) (mem_range.mp (mem_product.mp hq).2)
        he (le_of_not_gt ?_)
      exact fun ha => h' (mem_product.mpr ⟨hm _ hp ha, hm _ hq (by omega)⟩)
    · exact hw
    · exact le_rfl
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2)
      (fun z _ _ => le_max_right _ _)

theorem shift_price {d : Data} {g : ℕ} (h : d.Valid g) (H : ℕ) :
    ∃ C : ℝ, ∀ F, blur F H (lowEdge d) ≤ blur F H (carry (highEdge d)) + C := by
  obtain ⟨T,ht⟩ := large_comparison h H
  obtain ⟨C,hC⟩ := compact_loss (lowEdge d - carry (highEdge d)) H T
    (fun p q hp hq he hu => sub_nonpos.mpr (ht p q hp hq he hu))
  refine ⟨C, fun F => ?_⟩
  have he := hC F
  rw [map_sub] at he
  linarith

end Erdos749.Angular
