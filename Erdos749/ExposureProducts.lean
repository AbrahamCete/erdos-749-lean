import Erdos749.ExposureDraw

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Exact d-wise inclusion marginals suffice for *every* product test
depending on at most d coordinates, with arbitrary real coefficients. -/

variable {d : ℕ} {S A : Bits} {b : Coin} {v : Draw Bits}

lemma product_factor (T F : Bits) (f : ℕ → ℝ) :
    (∏ i ∈ T, if i ∈ F then f i else 0) = query T F * ∏ i ∈ T, f i := by
  by_cases h : T ⊆ F
  · rw [query,ite_eq_left h,one_mul]
    exact prod_congr rfl fun _ hi => ite_eq_left (h hi)
  · rw [query,ite_eq_right h,zero_mul]
    obtain ⟨i,hi,he⟩ := not_subset.mp h
    exact prod_eq_zero hi (ite_eq_right he)

lemma matchD.product (h : matchD d b S v) (ha : A ⊆ S) (hc : A.card ≤ d)
    (f g : ℕ → ℝ) :
    v.E (fun F => ∏ i ∈ A, if i ∈ F then f i else g i) =
      ∏ i ∈ A, (b.p i*f i + (1-b.p i)*g i) := by
  have he (F : Bits) :
      ∏ i ∈ A, (if i ∈ F then f i else g i) =
        ∑ T ∈ A.powerset, query T F * (∏ i ∈ T, (f i-g i)) * ∏ j ∈ A \ T, g j := by
    calc
      _ = ∏ i ∈ A, ((if i ∈ F then f i-g i else 0) + g i) := by
        exact prod_congr rfl fun _ _ => by split_ifs <;> ring
      _ = _ := by
        rw [prod_add]
        exact sum_congr rfl fun _ _ => by rw [product_factor]
  simp_rw [he]
  rw [Draw.sum_E]
  calc
    _ = ∑ T ∈ A.powerset, (∏ i ∈ T, (b.p i*(f i-g i))) * ∏ j ∈ A \ T, g j := by
      refine sum_congr rfl fun T ht => ?_
      have hs := mem_powerset.mp ht
      rw [Draw.scale_r,Draw.scale_r,h _ (hs.trans ha) ((card_le_card hs).trans hc),
        prod_mul_distrib]
    _ = _ := by
      rw [← prod_add]
      exact prod_congr rfl fun _ _ => by ring

end Erdos749.Moment.Exposure
