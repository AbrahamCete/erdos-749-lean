import Erdos749.LabelSlope

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

lemma cover.join {U : Finset (Finset ℕ)} (hu : U.card ≤ d) (hx : X ⊆ U.biUnion id)
    (hc : ∀ F ∈ U, cover F g r b) : cover X g r (d*b) := by
  have hh (F : U) := hc F F.property
  unfold cover at hh
  choose D hD hd he using hh
  let V := (univ : Finset U).biUnion D
  refine ⟨V,card_biUnion_le.trans ?_,?_,?_⟩
  · have hh := sum_le_sum (s := univ) fun F _ => hD F
    exact hh.trans (by simpa using Nat.mul_le_mul_right b hu)
  · intro x h
    obtain ⟨F,hF,hx⟩ := mem_biUnion.mp (hx h)
    obtain ⟨G,hG,hg⟩ := mem_biUnion.mp (hd ⟨F,hF⟩ hx)
    exact mem_biUnion.mpr ⟨G,mem_biUnion.mpr ⟨_,mem_univ _,hG⟩,hg⟩
  · intro G hG
    obtain ⟨F,_,hF⟩ := mem_biUnion.mp hG
    exact he F G hF

def locally (S : Set ℕ) (d : ℕ) (P : Finset ℕ → Prop) :=
  ∀ M : ℕ, ∃ U : Finset (Finset ℕ), U.card ≤ d ∧ box S M ⊆ U.biUnion id ∧ ∀ F ∈ U, P F

theorem locally.codes {S : Set ℕ} {P : Finset ℕ → Prop}
    (h : locally S d P) (hc : ∀ F, P F → cover F g r b) :
    localCodes S g r (d*b) := by
  intro M
  obtain ⟨U,hu,hx,ht⟩ := h M
  exact cover.join hu hx fun F hF => hc _ (ht _ hF)

theorem colors_zero {S : Set ℕ} (h : locally S d (fun X => colored X t r)) :
    upperLogDensity (S+S) = 0 ∧ (S+S).lowerDensity = 0 := by
  have hh := h.codes (fun _ h => colored.cover h)
  exact ⟨log_zero hh,lower_zero hh⟩

theorem slopes_zero {S : Set ℕ} (h : locally S d (fun X => slopeCopy X r)) :
    upperLogDensity (S+S) = 0 ∧ (S+S).lowerDensity = 0 := by
  have hh := h.codes (fun _ h => slopeCopy.cover h)
  exact ⟨log_zero hh,lower_zero hh⟩

end Erdos749.Label
