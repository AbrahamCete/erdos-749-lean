import Erdos749.CoralErase

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

namespace Pace
variable (q : Pace) {ι : Type} [Fintype ι]

/-- Transpose the incidence count. A fixed level and a small set of extra
parameters suffice to reconstruct as many generic coefficients as there
are distinct incidences on the active rows. -/
theorem debit (hd : 0 < d) {c : Slot ι d m → S} (hc : Generic c)
    (b : ι → S) (Z : ι → Finset S) (hz : ∀ i, (Z i).card ≤ m)
    (hv : ∀ i, ∀ z ∈ Z i, q.value hd c i z = b i)
    {X : Finset S} (hi : sky.Indep (↑((univ.image c) ∪ X) : Set S))
    (hx : Disjoint (univ.image c) X)
    (P : Finset S)
    (hP : ∀ L : Subfield S, Radical L → (∀ a ∈ P, a ∈ L) →
      (∀ x ∈ X, x ∈ L) ∧ (∀ i, ∀ z ∈ Z i, q.seen d L z)) :
    X.card + ∑ i, (Z i).card ≤ d+1 + Fintype.card ι + P.card := by
  choose B hB hb using fun i => q.erase hd c i (hz i) (hv i)
  let A : Finset (Slot ι d m) := univ.sigma B
  have ha : A.card = ∑ i, (Z i).card := by simp only [A,card_sigma,hB]
  let T := ((q.kit hd ∪ univ.image b) ∪ P) ∪ (univ \ A).image c
  have ht : ∀ x ∈ (univ.image c) ∪ X, generated T x := by
    intro x h L hL hh
    have H (a : S) (he : a ∈ P) := hh a (mem_union_left _ (mem_union_right _ he))
    rcases mem_union.mp h with h | h
    · obtain ⟨⟨i,r⟩,-,rfl⟩ := mem_image.mp h
      apply hb i L _ ((hP L hL H).2 i) _ _ r
      · intro a ha
        exact hh a (mem_union_left _ (mem_union_left _ (mem_union_left _ ha)))
      · exact hh _ (mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_image_of_mem b (mem_univ i)))))
      · intro u hu
        apply hh
        exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
          ⟨mem_univ _, fun h => hu (mem_sigma.mp h).2⟩))
    · exact (hP L hL H).1 x h
  have h := credit hi ht
  rw [card_union_of_disjoint hx,card_image_of_injective _ hc.1] at h
  have ht' : T.card ≤ d+1 + Fintype.card ι + P.card + (univ \ A).card := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le)
    refine (card_union_le ..).trans (Nat.add_le_add ?_ le_rfl)
    exact (card_union_le ..).trans (Nat.add_le_add (q.kit_card hd)
      (card_image_le.trans (card_univ.le)))
  have he := card_sdiff_add_card_eq_card (subset_univ A)
  omega

end Pace

end Erdos749.Coral
