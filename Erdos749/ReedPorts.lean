import Erdos749.ReedBridge

/-! A coverage bill fits in the same expectation as the cap tests. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

open Draw Real
variable {I K : Type*} [Field K] [Fintype K]

def slice (S : Finset (Vertex I K)) (i : I) := univ.filter fun x => (i,x) ∈ S

omit [Field K] in
@[simp] theorem mem_slice {x : K} {i : I} {S : Finset (Vertex I K)} :
    x ∈ slice S i ↔ (i,x) ∈ S := by simp [slice]

def holes (S : Finset (Vertex I K)) (i j : I) :=
  (univ.erase (0 : K)).filter fun z => ¬∃ x ∈ slice S i, ∃ y ∈ slice S j, x*y=z

def price (ij : I × I) (S : Finset (Vertex I K)) :=
  ∑ z ∈ univ.erase (0 : K), missed (crossings ij.1 ij.2 z) id S

lemma price_pos (ij : I × I) (S : Finset (Vertex I K)) : 0 ≤ price ij S :=
  sum_nonneg fun _ _ => missed_nn _ _ _

lemma price_covers (ij : I × I) (S : Finset (Vertex I K)) :
    (#(holes S ij.1 ij.2) : ℝ) ≤ price ij S := by
  rw [price,holes,← sum_boole]
  refine sum_le_sum fun z _ => ?_
  split
  · next hn =>
    have h : ¬∃ a ∈ crossings ij.1 ij.2 z, id a ⊆ S := by
      rintro ⟨a,ha,hs⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have hh := (mem_erase.mp (mem_filter.mp hx).1).1
      exact hn ⟨x,mem_slice.mpr (hs (mem_insert_self _ _)),z/x,
        mem_slice.mpr (hs (mem_insert_of_mem (mem_singleton_self _))),mul_div_cancel₀ _ hh⟩
    simp only [missed,h,ite_false,le_refl]
  · exact missed_nn _ _ _

lemma price_avg {A : Finset I} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) {ij : I × I}
    (h : ij ∈ A ×ˢ A) :
    (uniform (base K A) hp hq).avg (price ij) ≤
      ↑(Fintype.card K - 1) * exp (-((↑((Fintype.card K - 3) / 2) : ℝ) * p ^ 2)) := by
  obtain ⟨hi,hj⟩ := mem_product.mp h
  have he : #(univ.erase (0 : K)) = Fintype.card K - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
  unfold price
  rw [Draw.sum,← he, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun z hz => (request hi hj (mem_erase.mp hz).1).loss hp hq

def cost (A : Finset I) (ε : ℝ) (S : Finset (Vertex I K)) :=
  (ε * ↑(Fintype.card K - 1))⁻¹ * pay (A ×ˢ A) price S

lemma units_pos (K : Type*) [Field K] [Fintype K] :
    0 < (↑(Fintype.card K - 1) : ℝ) := by
  exact_mod_cast (Nat.sub_pos_of_lt (Fintype.one_lt_card))

lemma cost_pos (A : Finset I) {ε : ℝ} (he : 0 < ε) (S : Finset (Vertex I K)) :
    0 ≤ cost A ε S :=
  mul_nonneg (inv_nonneg.mpr (mul_pos he (units_pos K)).le)
    (pay_nonneg _ _ _ fun _ _ => price_pos _ _)

lemma cost_avg (A : Finset I) {ε p : ℝ} (he : 0 < ε) (hp : 0 ≤ p) (hq : p ≤ 1) :
    (uniform (base K A) hp hq).avg (cost A ε) ≤
      ↑(#A * #A) * exp (-((↑((Fintype.card K - 3) / 2) : ℝ) * p ^ 2)) / ε := by
  let D := uniform (base K A) hp hq
  have hh := D.pay_avg (F:=A ×ˢ A) (w:=price) (fun _ h => price_avg (K:=K) hp hq h)
  rw [card_product] at hh
  unfold cost
  rw [Draw.scale]
  have hn := units_pos K
  refine le_trans (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (mul_pos he hn).le)) ?_
  refine le_of_eq ?_
  field_simp

lemma cost_limit {A : Finset I} {S : Finset (Vertex I K)} {ε : ℝ} (he : 0 < ε)
    (hc : cost A ε S < 1) {i j : I} (hi : i ∈ A) (hj : j ∈ A) :
    (#(holes S i j) : ℝ) < ε * ↑(Fintype.card K - 1) := by
  rw [cost, inv_mul_lt_iff₀ (mul_pos he (units_pos K)), mul_one] at hc
  exact (price_covers (i,j) S).trans_lt ((pay_one (w:=price) (S:=S)
    (fun _ _ => price_pos _ _) (mem_product.mpr ⟨hi,hj⟩)).trans_lt hc)

end Erdos749.Reed
