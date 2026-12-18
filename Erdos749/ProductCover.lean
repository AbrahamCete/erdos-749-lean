import Erdos749.ProductTrees

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

/-!
Exponential cover lower bound for near-critical sets. C is a common
bound for all local and final ordered multiplicities.
-/

theorem tree_loss {ι : Type} {S : Finset ι} {G : ι → Finset ℕ} {m : ℕ}
    (ht : ∀ i ∈ S, Tree C m H (G i)) (ha : F ⊆ S.biUnion G)
    (hf : 2 ≤ F.card) (hc : ∀ t, ways F F t ≤ C) :
    4^m*(F.card^2)^(8*C+1) ≤
      S.card^2*3^m*(24*C)^(8*C)*H^(8*C+1) := by
  have hn : S.Nonempty := by
    by_contra! h
    simp [h] at ha
    simp [ha] at hf
  have hp : 0 < 4*C := by
    have := weight_bound hf hc
    have : 0 < (24*C)*totalWeight F := lt_of_lt_of_le (by have := hf; positivity) this
    by_contra! h
    have : C = 0 := by omega
    simp_all
  let q := 4*C
  obtain ⟨i,hi,hu⟩ := S.exists_max_image (fun i => power (G i) q) hn
  have hh : power F q ≤ S.card*power (G i) q :=
    (power_cover ha q).trans (by simpa using sum_le_card_nsmul _ _ _ hu)
  have he : 4^m*(power F q)^2 ≤ S.card^2*3^m*H^(2*q+1) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)).trans ?_
    rw [mul_pow,mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left _ ((ht i hi).power_save (le_refl _) hp)
  simpa only [show 2*q = 8*C by unfold q; ring] using save_to_size he hf hc

end Erdos749.Multiplicative
