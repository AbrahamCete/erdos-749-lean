import Erdos749.AmpRate

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

open Packets.Clusters

/-- Both sumsets can have arbitrarily high upper density. The large
mixed peaks are forced for every response with a bounded Sidon cover.
No synchronisation of the two sets of high points is asserted. -/
theorem both {h : ℕ} (hh : 0 < h) (hf : plan K f) (hj : J^4 = K+6)
    (hk : 3082 ≤ K+6) (hb : 144*(64*K+20)*(2*h+4)+48 ≤ 4*b^2) (φ : ℕ → ℕ) :
    ∃ D B, (∀ n, sumRep D n ≤ 144*(64*K+20)*(2*h+4)+48) ∧
      (∃ᶠ X in atTop, ∀ i < h,
        1-(372:ℝ)/(K+6) ≤ (D+D).partialDensity Set.univ (X*slowRatio X^i)) ∧
      (D+D).lowerDensity = 0 ∧ Flag.universal D φ ∧
      sharp_on D K (clock J f) ∧ paired D B b K (clock J f) := by
  have hc : 4 ≤ Clusters.ceiling h K := by unfold Clusters.ceiling; omega
  have ht := (generic_rate hf hj hk hc ((ceiling_eq h K).le.trans hb)).and
    ((Flag.residual hc φ).and (generic_clusters hh (slow_scalable h K)))
  obtain ⟨x,⟨hs,B,hB⟩,⟨_,hu⟩,hp⟩ := (dense_of_mem_residual ht).nonempty
  have hm : compatible (sequence x) (sequence x) (Clusters.ceiling h K) :=
    fun n => (self _ _).le.trans (x.property n)
  exact ⟨sequence x,B,fun n => (x.property n).trans_eq (ceiling_eq _ _),
    hp,hu.sparse.zero hm,hu,hs,hB⟩

/-- There are admissible sequences of cutoffs for every layer count. -/
theorem exists_plan (K : ℕ) : ∃ f, plan K f := by
  let f := Nat.rec (motive := fun _ => ℕ) 8 (fun _ x => 8*(K+6)*x^2)
  exact ⟨f,le_refl 8,fun _ => le_refl _⟩

end Erdos749.Trap.Amp
