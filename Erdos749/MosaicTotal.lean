import Erdos749.MosaicCentre
import Erdos749.MosaicReceipt

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

open Quint
variable {X Y S T A B : V} {n i j m R : ℕ} {a : Coin} {δ ε : ℝ} {D : Finset V}

lemma one_sheet (h : Control a δ ε) (hx : X.card ≤ 5) (ha : A.card ≤ 5)
    (hw : wt a A ≠ 0) (hd : ∀ F ∈ D, Due X F ∧ ∃ B, Frame X F A B) :
    ∑ F ∈ D, wt a F ≤ 84000*ε := by
  choose! b hb using (fun F hF => (hd F hF).2)
  have he (F) (hF : F ∈ D) : b F ∈ D.image b := mem_image_of_mem b hF
  rw [← sum_fiberwise_of_maps_to he]
  apply le_trans _ (sheet_cost (D := D.image b) h ha hw ?_)
  · refine sum_le_sum fun B _ => frame_cost h hx ?_
    intro F hF
    obtain ⟨hg,rfl⟩ := mem_filter.mp hF
    exact ⟨(hd _ hg).1,hb _ hg⟩
  intro B hB
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hB
  exact or_iff_not_imp_left.mpr ((hb F hF).rest (hd _ hF).1.clean (hd _ hF).1.small)

lemma due_cost (h : Control a δ ε) (hx : X.card ≤ 5) (hw : wt a X ≠ 0)
    (hd : ∀ F ∈ D, Due X F) : ∑ F ∈ D, wt a F ≤ 2700000*ε := by
  choose! g b hg using (fun F hF => anchor (hd F hF).clean (hd F hF).large (hd F hF).covered)
  have he (F) (hF : F ∈ D) : g F ∈ X.powerset := mem_powerset.mpr (hg F hF).old
  rw [← sum_fiberwise_of_maps_to he]
  have hh (A) (ha : A ∈ X.powerset) :
      ∑ F ∈ D with g F = A, wt a F ≤ 84000*ε := by
    have hu := mem_powerset.mp ha
    have hp := ((lt_of_le_of_ne (wt_pos a X) hw.symm).trans_le (down a hu)).ne'
    apply one_sheet h hx ((card_le_card hu).trans hx) hp
    intro F hF
    obtain ⟨hf,rfl⟩ := mem_filter.mp hF
    exact ⟨hd _ hf,_,hg _ hf⟩
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul,card_powerset]
  have hs : ((2^X.card:ℕ):ℝ) ≤ 32 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
  linarith only [mul_le_mul_of_nonneg_right hs h.positive.le,h.positive]

lemma tail_price (h : Control a δ ε) (hx : X.card ≤ 5) (hw : wt a X ≠ 0)
    (hd : ∀ Y ∈ D, Y.card ≤ 5 ∧ premium (X ∪ Y) ≠ 0) :
    ∑ Y ∈ D, Quint.pay a δ X Y ≤ 87000000*ε := by
  have he (Y) (_ : Y ∈ D) : shared X Y ∈ X.powerset := mem_powerset.mpr inter_subset_left
  rw [← sum_fiberwise_of_maps_to he]
  have hf (T : V) : ∑ Y ∈ D with shared X Y = T, Quint.pay a δ X Y ≤ 2700000*ε := by
    let C := D.filter (fun Y => shared X Y = T)
    have hi := slice_inj (B := C) (X := X) (A := T) (fun _ hy => (mem_filter.mp hy).2)
    have hp : ∀ F ∈ C.image (tail X), Due X F := by
      intro F hF
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hF
      obtain ⟨hb,hp⟩ := hd _ (mem_filter.mp hy).1
      obtain ⟨hg,hu⟩ := premium_cover hp
      rw [← tail_add] at hg hu
      exact ⟨disjoint_left.mpr fun _ h hh => (mem_sdiff.mp hh).2 h,
        (card_le_card sdiff_subset).trans hb,hg,hu⟩
    have hu := due_cost h hx hw hp
    rw [sum_image hi] at hu
    exact (sum_le_sum (fun _ _ => Quint.pay_le h X _)).trans hu
  apply le_trans (sum_le_sum fun T _ => hf T)
  rw [sum_const,nsmul_eq_mul,card_powerset]
  have hs : ((2^X.card:ℕ):ℝ) ≤ 32 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
  linarith only [mul_le_mul_of_nonneg_right hs h.positive.le,h.positive]

lemma premium_cost (h : Control a δ ε) (hx : X.card ≤ 5) (hw : wt a X ≠ 0)
    (hd : ∀ Y ∈ D, Y.card ≤ 5) :
    ∑ Y ∈ D, Quint.pay a δ X Y * |premium (X ∪ Y)| ≤ δ^2 := by
  let C := D.filter fun Y => premium (X ∪ Y) ≠ 0
  have he : ∑ Y ∈ C, Quint.pay a δ X Y ≤ 87000000*ε := tail_price h hx hw
    fun Y hy => ⟨hd Y (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have hh (Y) (hy : Y ∈ C) : |premium (X ∪ Y)| ≤ 1100000 :=
    premium_bound ((card_union_le _ _).trans (Nat.add_le_add hx (hd Y (mem_filter.mp hy).1)))
  rw [← sum_subset (show C ⊆ D from filter_subset _ _) (by
    intro Y hy hn
    have hg : premium (X ∪ Y) = 0 := Classical.byContradiction fun g => hn (mem_filter.mpr ⟨hy,g⟩)
    rw [hg,abs_zero,mul_zero])]
  apply (sum_le_sum fun Y hy => mul_le_mul_of_nonneg_left (hh Y hy) (Quint.pay_pos h X Y)).trans
  rw [← Finset.sum_mul]
  linarith only [he,h.positive,h.margin]

end Erdos749.Moment.Mosaic
