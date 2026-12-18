import Erdos749.FlagSignal
import Erdos749.TrapBaire

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

open Packets.Clusters

structure universal (D : Set ℕ) (φ : ℕ → ℕ) : Prop where
  sparse : desired φ D
  allSets : ∀ B : Set ℕ, 0 < (B+B).lowerDensity → signal D B
  capped : ∀ (k : ℕ) (B : Set ℕ), (∀ n, sumRep B n < 2^(k+1)) →
    0 < (B+B).lowerDensity → rate D B (costFactor k k)
  powers : ∀ k p q : ℕ, q*(3^k-1) < p*(2*3^k) →
    ∃ C : ℕ, 0 < C ∧ ∀ B : Set ℕ, (∀ n, sumRep B n < 2^(k+1)) → abundant B p q →
      rate D B C

theorem residual (hc : 4 ≤ c) (φ : ℕ → ℕ) :
    ∀ᶠ x in _root_.residual (Space c),
      (∃ᶠ X in atTop, (1:ℝ)/8 ≤ (sequence x + sequence x).partialDensity Set.univ X) ∧
        universal (sequence x) φ := by
  refine ((generic_test hc φ).and (generic_tests hc)).mono ?_
  rintro x ⟨⟨he,h₁,h₂⟩,ht⟩
  exact ⟨he,h₁,h₂,fun _ _ => dense_rate ht,fun _ _ _ => above_threshold ht⟩

theorem at_four (φ : ℕ → ℕ) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧
      (∃ᶠ X in atTop, (1:ℝ)/8 ≤ (D+D).partialDensity Set.univ X) ∧ universal D φ := by
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (residual (le_refl 4) φ)).nonempty
  exact ⟨sequence x,x.property,hx⟩

theorem near_full {h : ℕ} (hh : 0 < h) {ε : ℝ} (he : 0 < ε) (φ : ℕ → ℕ) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 144*(64*⌈372/ε⌉₊+20)*(2*h+4) + 48) ∧
      (∃ᶠ X in atTop, ∀ i < h, 1-ε ≤ (D+D).partialDensity Set.univ (X*slowRatio X^i)) ∧
      universal D φ ∧ (D+D).lowerDensity = 0 := by
  let K := ⌈372/ε⌉₊
  have hc : 4 ≤ Clusters.ceiling h K := by unfold Clusters.ceiling; omega
  have ht := (residual hc φ).and (generic_clusters hh (slow_scalable h K))
  obtain ⟨x,⟨_,hu⟩,hx⟩ := (dense_of_mem_residual ht).nonempty
  have hK : 372 / ((K:ℝ)+6) ≤ ε := by
    have hu := (div_le_iff₀ he).mp (show 372/ε ≤ (K:ℝ) from Nat.le_ceil _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hm : compatible (sequence x) (sequence x) (Clusters.ceiling h K) :=
    fun n => (self _ _).le.trans (x.property n)
  exact ⟨sequence x,fun n => (x.property n).trans_eq (ceiling_eq _ _),
    hx.mono fun _ hy i hi => (sub_le_sub_left hK 1).trans (hy i hi),hu,hu.sparse.zero hm⟩

end Erdos749.Trap.Flag
