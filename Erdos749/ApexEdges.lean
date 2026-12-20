import Erdos749.MosaicWeight
import Erdos749.JointMarginals

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

/-! Private completions for products of *actual* hole indicators. -/

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

def trail (X Y : V) (n : ℕ) := X.filter fun a => ∃ b ∈ Y, a+b=n

@[simp] lemma mem_trail : a ∈ trail X Y n ↔ a ∈ X ∧ ∃ b ∈ Y, a+b=n := mem_filter

lemma trail_card (X n) : (trail X X n).card = Mosaic.r X n := by
  rw [Mosaic.r, ← Quint.reps_card]
  congr 1
  ext i
  simp only [mem_trail, Quint.reps, mem_filter,mem_range]
  constructor
  · rintro ⟨hi,j,hj,h⟩
    exact ⟨by omega,hi,by rwa [show n-i=j by omega]⟩
  rintro ⟨hi,hj,hk⟩
  exact ⟨hj,n-i,hk,by omega⟩

lemma trail_swap (X Y n) : (trail X Y n).card = (trail Y X n).card := by
  refine card_bij (fun i _ => n-i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,j,hj,h⟩ := mem_trail.mp hi
    rw [show n-i=j by omega]
    exact mem_trail.mpr ⟨hj,i,hi,by omega⟩
  · intro i hi j hj h
    obtain ⟨_,u,_,hu⟩ := mem_trail.mp hi
    obtain ⟨_,v,_,hv⟩ := mem_trail.mp hj
    omega
  intro i hi
  obtain ⟨hi,j,hj,h⟩ := mem_trail.mp hi
  exact ⟨j,mem_trail.mpr ⟨hj,i,hi,by omega⟩,by omega⟩

lemma trail_union (X Y n) :
    Mosaic.r (X ∪ Y) n ≤ Mosaic.r X n + Mosaic.r Y n + 2*(trail Y X n).card := by
  have he : trail (X ∪ Y) (X ∪ Y) n ⊆
      (trail X X n ∪ trail Y Y n) ∪ (trail Y X n ∪ trail X Y n) := by
    intro i hi
    simp only [mem_union,mem_trail] at *
    grind
  have hh := (card_le_card he).trans (card_union_le _ _)
  have hu := card_union_le (trail X X n) (trail Y Y n)
  have hv := card_union_le (trail Y X n) (trail X Y n)
  rw [trail_card] at hh
  rw [trail_card,trail_card] at hu
  rw [trail_swap X Y] at hv
  omega

lemma trail_le (X Y n) : (trail X Y n).card ≤ X.card := card_filter_le _ _

lemma grows (X Y n) : Mosaic.r (X ∪ Y) n ≤ Mosaic.r X n + 2*Y.card := by
  have he : trail (X ∪ Y) (X ∪ Y) n ⊆ trail X X n ∪ (Y ∪ trail X Y n) := by
    intro i hi
    simp only [mem_union,mem_trail] at *
    grind
  have hh := (card_le_card he).trans (card_union_le _ _)
  have hu := card_union_le Y (trail X Y n)
  rw [trail_card,trail_card] at hh
  rw [trail_swap X Y] at hu
  have := trail_le Y X n
  omega

def cap (C : ℕ) (X : V) := ∀ n, Mosaic.r X n ≤ C

lemma cap.sub (h : cap C X) (hu : Y ⊆ X) : cap C Y :=
  fun n => (Mosaic.rmono hu n).trans (h n)

/-- An arbitrary finite set of *targets*, all required to be missed. -/
def Omit (T F : V) := ∀ n ∈ T, ∀ i ∈ F, ∀ j ∈ F, i+j ≠ n

lemma omit_iff : Omit T F ↔ ∀ n ∈ T, Mosaic.r F n = 0 := by
  simp only [Omit,← trail_card,card_eq_zero,← not_nonempty_iff_eq_empty,Finset.Nonempty,mem_trail]
  grind

lemma Omit.sub (h : Omit T F) (hu : G ⊆ F) : Omit T G :=
  fun _ hn _ hi _ hj => h _ hn _ (hu hi) _ (hu hj)

lemma omit_single (n F) : Omit {n} F ↔ Mosaic.r F n = 0 := by simp [omit_iff]

def vacant (T X : V) : M := fun F => if X ⊆ F ∧ Omit T F then 1 else 0

lemma vacant_empty (X) : vacant ∅ X = Marked.test X := by
  ext F
  simp [vacant,Omit,Marked.test]

end Erdos749.Moment.Apex
