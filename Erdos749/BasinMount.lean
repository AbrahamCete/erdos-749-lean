import Erdos749.BasinReckoning

/-! A new row starts slightly before the previous cut. Unlike a
construction with gaps, four kinds of sums must coexist. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

variable {Z : Finset ℕ}

lemma price_union (hz : Z ⊆ Y ∪ X)
    (hy : sumRep (↑Y) t ≤ j) (hx : Costs (PairAt X X t) k)
    (hm : Costs (PairAt X Y t) l) :
    sumRep (↑Z) t ≤ j+k+l+l := by
  have hh : Costs (PairAt Y Y t) j := by
    refine (Costs.project (hauls Y t) Prod.fst ?_).weaken ((count_hauls ..).le.trans hy)
    rintro u ⟨hu,v,hv,he⟩
    exact ⟨_,haul hu hv he,rfl⟩
  apply Production.to_sum
  apply (((hh.add hx).add hm).add hm.flip).restrict
  rintro x ⟨hxZ,y,hyZ,he⟩
  rcases mem_union.mp (hz hxZ) with h₁|h₁ <;> rcases mem_union.mp (hz hyZ) with h₂|h₂
  · exact Or.inl (Or.inl (Or.inl ⟨h₁,_,h₂,he⟩))
  · exact Or.inr ⟨h₁,_,h₂,he⟩
  · exact Or.inl (Or.inr ⟨h₁,_,h₂,he⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨h₁,_,h₂,he⟩))

def first (s : ℕ) := 2^(s-9)

structure Base (Y : Finset ℕ) (s e : ℕ) : Prop where
  ends : ∀ y ∈ Y, y < 2^s
  global : ∀ t, sumRep (↑Y) t ≤ scale e
  tail : ∀ t ≥ first s, sumRep (↑Y) t ≤ Inlet.budget e

structure Stage (Y Z : Finset ℕ) (s e c : ℕ) : Prop where
  keeps : Y ⊆ Z
  delay : ∀ z ∈ Z, z ∉ Y → first s ≤ z
  ends : ∀ z ∈ Z, z < endAt s e
  global : ∀ t, sumRep (↑Z) t ≤ scale e
  join : ∀ t ≥ first s, mild e * sumRep (↑Z) t ≤ chargeFactor c * scale e
  tail : ∀ t ≥ clearAt s e, sumRep (↑Z) t ≤ Inlet.budget e
  bright : lit (↑Z) s e

lemma base_zero (s e : ℕ) : Base ∅ s e := by
  have empty (t : ℕ) : sumRep (↑(∅ : Finset ℕ)) t = 0 :=
    offload (w:=0) (by simp) (by omega)
  exact ⟨by simp,fun t => (empty t).le.trans (Nat.zero_le _),
    fun t _ => (empty t).le.trans (Nat.zero_le _)⟩

lemma starts_late (h : Window e s) : 2*2^s ≤ clearAt s e := by
  have hh := h.comfort
  exact Reed.Power.mul (le_refl (2^1)) (le_refl (2^s))
    (show 1+s ≤ s+65*amp e by omega)

end Erdos749.Basin
