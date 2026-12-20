import Erdos749.ApexPieces

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

structure Ground (D : V) (C d s z : ℕ) : Prop where
  room : 16*(d+1)^2 * 2^s ≤ z
  core : 2*D.card ≤ z^11
  tight : cap C D
  early : ∀ n < z^20, 0 < Mosaic.r D n

structure Legal (D : V) (d s : ℕ) (T X : V) : Prop where
  free : Disjoint D X
  missed : Omit T (D ∪ X)
  order : T.card ≤ 2^s
  degree : X.card ≤ d

abbrev jobs (T : V) (d : ℕ) := T ×ˢ range (d+5)

lemma Ground.reserve (h : Ground D C d s z) (hu : Legal D d s T X) :
    16 ≤ z ∧ (D ∪ X).card ≤ z^11 ∧ 2*(jobs T d).card ≤ z ∧ T.card ≤ z := by
  have he := h.room
  have ht := hu.order
  have hx := hu.degree
  have hj : (jobs T d).card = T.card*(d+5) := by simp [jobs]
  have hk := Nat.mul_le_mul_right (d+5) ht
  have hs : 1 ≤ 2^s := Nat.one_le_two_pow
  have hh : 16*(d+1)^2 ≤ z := (Nat.le_mul_of_pos_right _ hs).trans he
  have hz : 16 ≤ z := by nlinarith
  have hd : 2^s ≤ z := (Nat.le_mul_of_pos_left _ (by positivity)).trans he
  have hp : z ≤ z^11 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < z) (show 1 ≤ 11 by decide)
  have hc := card_union_le D X
  refine ⟨hz,hc.trans ?_,?_,ht.trans hd⟩
  · have := h.core
    have : 2*d ≤ z := by nlinarith
    omega
  rw [hj]
  calc
    _ ≤ 2*(2^s*(d+5)) := Nat.mul_le_mul_left 2 hk
    _ = (2*(d+5))*2^s := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (by nlinarith : 2*(d+5) ≤ 16*(d+1)^2)).trans he

lemma Legal.late (hh : Legal D d s T X) (h : Ground D C d s z) (hn : n ∈ T) :
    z^20 ≤ n := by
  by_contra! h'
  have he := (omit_iff.mp hh.missed n hn)
  have := (h.early n h').trans_le (Mosaic.rmono (subset_union_left (s₂ := X)) n)
  omega

lemma cultivate (h : Ground D C d s z) (hu : Legal D d s T X)
    (I : Finset (ℕ × ℕ)) (hi : I ⊆ jobs T d) :
    ∃ Y, Quiet (D ∪ X) T Y z ∧ Y.card = 2*I.card ∧
      (∀ m ∈ T, (trail Y Y m).card = 2*(I.filter (fun p => p.1=m)).card) ∧
      diff D (X ∪ Y) (vacant T X) ≠ 0 := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨∅,quiet_empty _ _ _,by simp,by simp [trail],?_⟩
    rw [union_empty,diff_begin hu.free hu.missed]
    exact pow_ne_zero _ (by norm_num)
  | @insert p I hp ih =>
    obtain ⟨hp',hi'⟩ := insert_subset_iff.mp hi
    obtain ⟨Y,hy,hc,he,hv⟩ := ih hi'
    have hn := (mem_product.mp hp').1
    obtain ⟨hz,hw,hj,ht⟩ := h.reserve hu
    have hh : Room (D ∪ X) Y T z :=
      ⟨hz,hw,hc.le.trans ((Nat.mul_le_mul_left _ (card_le_card hi')).trans hj),ht,hy.heat⟩
    obtain ⟨a,b,hf,hq⟩ := hh.extend hy hn (hu.late h hn)
    refine ⟨_,hq,?_,?_,?_⟩
    · rw [hf.size,hc,card_insert_of_notMem hp]
      omega
    · intro m hm
      rw [hf.more hm,he m hm,filter_insert]
      have hp₁ : p ∉ I.filter (fun q => q.1=m) := fun g => hp (mem_filter.mp g).1
      by_cases hg : p.1=m
      · simp [hg,hp₁]
        omega
      simp [hg,Ne.symm hg]
    rw [union_insert,union_insert]
    rw [union_assoc] at hf
    rw [hf.step (subset_union_left.trans subset_union_right)]
    exact neg_ne_zero.mpr hv

lemma plant (h : Ground D C d s z) (hu : Legal D d s T X) :
    ∃ Y, Quiet (D ∪ X) T Y z ∧ (∀ m ∈ T, (trail Y Y m).card = 2*d+10) ∧
      diff D (X ∪ Y) (vacant T X) ≠ 0 := by
  obtain ⟨Y,hy,_,he,hv⟩ := cultivate h hu _ Subset.rfl
  refine ⟨Y,hy,?_,hv⟩
  intro m hm
  have hj : (jobs T d).filter (fun p => p.1=m) = {m} ×ˢ range (d+5) := by
    ext ⟨i,j⟩
    simp [jobs]
    grind
  rw [he m hm,hj]
  simp
  omega

lemma safe (h : Ground D C d s z) (hu : Legal D d s T X) (hy : Quiet (D ∪ X) T Y z)
    (he : ∀ m ∈ T, (trail Y Y m).card = 2*d+10) : cap (C+4*d+18) (D ∪ (X ∪ Y)) := by
  intro n
  rw [← union_assoc]
  have hh := trail_union (D ∪ X) Y n
  have hv := grows D X n
  have hc := hu.degree
  have hd := h.tight n
  have ht := hy.touches n
  rw [← trail_card Y] at hh
  by_cases hn : n ∈ T
  · have := he n hn
    omega
  have := hy.sparse n hn
  omega

end Erdos749.Moment.Apex
