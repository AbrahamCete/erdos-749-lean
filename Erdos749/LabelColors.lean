import Erdos749.LabelTransfer

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

open Packets

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

/-!
A finite union of Sidon alphabets need not itself have bounded
difference multiplicity. First partition by the vector of colors.
-/

lemma two_sidon (h : ∀ n, ways A A n ≤ 2) :
    sidon ((fun n : ℕ => (n:ℤ)) '' (A : Set ℕ)) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
  simp only [Nat.cast_inj] at *
  have he' : x+y=z+w := by omega
  by_contra! hh
  have ht := h (z+w)
  have h₁ : (x,y) ∈ solutions A A (z+w) := mem_solutions.mpr ⟨⟨hx,hy⟩,he'⟩
  have h₂ : (z,w) ∈ solutions A A (z+w) := mem_solutions.mpr ⟨⟨hz,hw⟩,rfl⟩
  by_cases hu : z=w
  · have h₃ : (y,x) ∈ solutions A A (z+w) :=
      mem_solutions.mpr ⟨⟨hy,hx⟩,(add_comm _ _).trans he'⟩
    have hs : ({(x,y),(y,x),(z,w)} : Finset Pair) ⊆ solutions A A (z+w) := by
      simp [insert_subset_iff,h₁,h₂,h₃]
    have ha := (card_le_card hs).trans ht
    rw [card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega),card_singleton] at ha
    omega
  · have h₃ : (w,z) ∈ solutions A A (z+w) :=
      mem_solutions.mpr ⟨⟨hw,hz⟩,add_comm _ _⟩
    have hs : ({(x,y),(w,z),(z,w)} : Finset Pair) ⊆ solutions A A (z+w) := by
      simp [insert_subset_iff,h₁,h₂,h₃]
    have ha := (card_le_card hs).trans ht
    rw [card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega),card_singleton] at ha
    omega

def colors (B : Set ℤ) (t : ℕ) :=
  ∃ D : Finset (Finset ℕ), D.card ≤ t ∧
    (∀ F ∈ D, ∀ n, ways F F n ≤ 2) ∧
    ∀ x ∈ B, ∃ F ∈ D, x ∈ (fun n : ℕ => (n:ℤ)) '' (F : Set ℕ)

lemma colors.mono {B C : Set ℤ} (h : colors B t) (h' : C ⊆ B) : colors C t := by
  obtain ⟨D,h₁,h₂,h₃⟩ := h
  exact ⟨D,h₁,h₂,fun x hx => h₃ x (h' hx)⟩

end Erdos749.Label
