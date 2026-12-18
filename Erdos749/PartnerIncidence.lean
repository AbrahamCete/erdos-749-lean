import Erdos749.PartnerLinear

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The linear part of the mixed increment is controlled globally
by short pairs; no individual bound on the number of copies of a
particular nonzero difference is needed. -/

def level (D : Set ℕ) (F : Finset ℕ) (n : ℕ) :=
  (F.filter (matchesAt D n)).card

def marked (D : Set ℕ) (x : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  if matchesAt D n x then f n else 0

lemma line (hd : economy D p d) (hi : I ⊆ range N)
    (he : a < N) (ha : a ∉ I) (T : Finset ℕ) :
    (∑ x ∈ I, ∑ n ∈ T, if matchesAt D n x ∧ matchesAt D n a then 1 else 0)
      ≤ d*N^(p+1) := by
  let V := (I ×ˢ T).filter (fun v => matchesAt D v.2 v.1 ∧ matchesAt D v.2 a)
  let f := fun v : Pair => (v.2-v.1,v.2-a)
  have hh : Set.InjOn f V := by
    intro v hv w hw h
    obtain ⟨_,⟨hx,_⟩,hy,_⟩ := mem_filter.mp hv
    obtain ⟨_,⟨hx',_⟩,hy',_⟩ := mem_filter.mp hw
    simp only [f,Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hu : (V.image f).card ≤ d*N^(p+1) := by
    refine hd _ _ ?_
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,⟨hx,h₁⟩,hy,h₂⟩ := mem_filter.mp hv
    have h := (mem_product.mp ht).1
    have := mem_range.mp (hi h)
    have h' : v.1 ≠ a := by rintro he; exact ha (he ▸ h)
    exact ⟨h₁,h₂,by unfold f; omega,by unfold f; omega,by unfold f; omega⟩
  rw [card_image_of_injOn hh] at hu
  unfold V at hu
  rw [card_filter,sum_product] at hu
  exact hu

lemma level_sum (hd : economy D p d) (hi : I ⊆ range N)
    (hf : F ⊆ range N) (hh : Disjoint F I) (T : Finset ℕ) :
    (∑ x ∈ I, ∑ n ∈ T, marked D x (level D F) n) ≤ F.card*(d*N^(p+1)) := by
  calc
    _ = ∑ x ∈ I, ∑ n ∈ T, ∑ a ∈ F,
        if matchesAt D n x ∧ matchesAt D n a then 1 else 0 := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun n _ => ?_
      unfold marked level
      rw [card_filter]
      by_cases h : matchesAt D n x <;> simp [h]
    _ = ∑ a ∈ F, ∑ x ∈ I, ∑ n ∈ T,
        if matchesAt D n x ∧ matchesAt D n a then 1 else 0 := by
      rw [sum_comm (s := F)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := (sum_le_sum (s := F) fun a ha =>
      line hd hi (mem_range.mp (hf ha)) (disjoint_left.mp hh ha) T).trans_eq
        (by rw [sum_const,smul_eq_mul])

lemma marked_sum (hs : sparse D c) (hi : I ⊆ range (2*L^2)) (T : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ I, ∑ n ∈ T, marked D x f n) ≤ c*L*(∑ n ∈ T, f n) := by
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  have h : (I.filter (matchesAt D n)).card ≤ c*L :=
    (card_le_card (filter_subset_filter _ hi)).trans (hs.slice _ _)
  unfold marked
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

end Erdos749.Trap.Partner
