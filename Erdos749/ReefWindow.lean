import Erdos749.ReefPeel

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {X Y : Finset ℕ} {a c x y : ℕ}
/-- An interval narrow enough to remove the bounded common torsion. -/
def Window (M D : ℕ) (X : Finset ℕ) :=
  ∃ t : ℕ, ∀ x ∈ X, t*M ≤ 2*D*x ∧ 2*D*x < (t+1)*M

lemma Window.precise (h : Window M D X) (hd : 0 < D)
    (hx : x ∈ X) (hy : y ∈ X) (ha : a ∈ X) (hc : c ∈ X)
    (he : D*(x+y) ≡ D*(a+c) [MOD M]) : x+y=a+c := by
  obtain ⟨t,ht⟩ := h
  have limits {x y : ℕ} (h1 : x ∈ X) (h2 : y ∈ X) :
      t*M ≤ D*(x+y) ∧ D*(x+y) < t*M+M := by
    obtain ⟨h1,h1'⟩ := ht _ h1
    obtain ⟨h2,h2'⟩ := ht _ h2
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨hxy,hxy'⟩ := limits hx hy
  obtain ⟨hac,hac'⟩ := limits ha hc
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hxy
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hac
  rw [hu,hv] at he
  have huv := (he.add_left_cancel' _).eq_of_lt_of_lt (by omega) (by omega)
  exact Nat.eq_of_mul_eq_mul_left hd (by rw [hu,hv,huv])

lemma Window.zero : Window M D {0} ↔ 0 < M := by
  simp [Window]

lemma select_window (h : Sits M X) (hm : 0 < M) (hd : 0 < D) :
    ∃ Y ⊆ X, Window M D Y ∧ X.card ≤ 2*D*Y.card := by
  let f x := 2*D*x/M
  let Z (t : ℕ) := X.filter fun x => f x=t
  have hf : ∀ x ∈ X, f x ∈ range (2*D) := fun x hx =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
      (Nat.mul_lt_mul_of_pos_left (h _ hx) (by omega)))
  obtain ⟨t,_,ht⟩ := exists_max_image (range (2*D)) (fun t => (Z t).card)
    (nonempty_range_iff.mpr (by omega))
  refine ⟨Z t,filter_subset ..,⟨t,?_⟩,?_⟩
  · intro x hx
    rw [← (mem_filter.mp hx).2]
    exact ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)⟩
  · rw [card_eq_sum_card_fiberwise hf]
    exact (sum_le_sum ht).trans_eq (by rw [sum_const,card_range,smul_eq_mul])

lemma Calm.smaller (h : Calm M X X B) (h' : Y ⊆ X) : Calm M Y Y B := by
  intro T
  apply le_trans _ (h T)
  exact card_le_card (filter_subset_filter _ (product_subset_product h' h'))

lemma Rich.select (h : Rich M X (B^2)) (h' : X.card ≤ 2*D*Y.card) :
    Rich M Y ((2*D*B)^2) := by
  exact (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h' 2))).trans_eq (by ring)

end Erdos749.Reef
