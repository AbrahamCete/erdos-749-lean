import Erdos749.InletCapital

/-! No additive accumulation through restarts. A target before the
first new point uses only the old set; afterwards both addends cannot
be old. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {Z : Finset ℕ} {A B : Set ℕ}

lemma prefix_le (h : ∀ x ≤ t, x ∈ A → x ∈ B) : sumRep A t ≤ sumRep B t := by
  rw [sumRep_def,sumRep_def]
  apply card_le_card
  rintro ⟨x,y⟩ hxy
  obtain ⟨he,hx,hy⟩ := mem_filter.mp hxy
  have hh : x+y=t := mem_antidiagonal.mp he
  exact mem_filter.mpr ⟨he,h _ (show x ≤ t by omega) hx,h _ (show y ≤ t by omega) hy⟩

lemma offload (h : ∀ x ∈ Z, x < w) (ht : 2*w ≤ t) : sumRep (↑Z) t = 0 := by
  rw [sumRep_def,card_eq_zero,eq_empty_iff_forall_notMem]
  rintro ⟨x,y⟩ hx
  simp only [mem_filter] at hx
  obtain ⟨he,hx,hy⟩ := hx
  have : x+y=t := mem_antidiagonal.mp he
  have := h x hx
  have := h y hy
  omega

lemma extend (hy : ∀ y ∈ Y, 2*y < u) (hx : ∀ x ∈ X, u ≤ x)
    (hz : Z ⊆ Y ∪ X) (hu : ∀ x ∈ Z, x < w)
    (hY : ∀ t, sumRep (↑Y) t ≤ n) (hX : ∀ t, Costs (PairAt X X t) k)
    (hM : ∀ t < 2*w, Costs (PairAt X Y t) l) (hc : k+l+l ≤ n) (t : ℕ) :
    sumRep (↑Z) t ≤ n := by
  by_cases ht : 2*w ≤ t
  · rw [offload hu ht]
    exact Nat.zero_le _
  by_cases ht' : t < u
  · refine (prefix_le ?_).trans (hY t)
    intro x hxt hxZ
    rcases mem_union.mp (hz hxZ) with h|h
    · exact h
    · have := hx x h
      omega
  have hm := hM t (by omega)
  apply Production.to_sum
  apply ((((hX t).add hm).add hm.flip).weaken hc).restrict
  rintro x ⟨hxZ,y,hyZ,he⟩
  rcases mem_union.mp (hz hxZ) with h₁|h₁ <;> rcases mem_union.mp (hz hyZ) with h₂|h₂
  · have := hy x h₁
    have := hy y h₂
    omega
  · exact Or.inr ⟨h₁,_,h₂,he⟩
  · exact Or.inl (Or.inr ⟨h₁,_,h₂,he⟩)
  · exact Or.inl (Or.inl ⟨h₁,_,h₂,he⟩)

end Erdos749.Inlet
