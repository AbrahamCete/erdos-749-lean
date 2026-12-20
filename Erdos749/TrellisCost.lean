import Erdos749.TrellisBudget

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Submodule Module Function
variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k : ℕ}
variable [Fintype V] [Fintype W] [Fintype (V →ₗ[K] V)]
variable [Fintype K] {p : ℕ} {s : Finset V}

set_option exponentiation.threshold 1024 in
lemma cell_cost (hp : 2 ≤ p) (hK : Fintype.card K = p)
    (L : V →ₗ[K] W) (hL : Surjective L) (hw : Fintype.card W = p^1500)
    {u d : ℕ} (hs : s.card ≤ p^d) (hu : 750 ≤ u)
    (hd : d*750+1500+750+15001 ≤ 1500*750+u*750) :
    Safe (fun G : V →ₗ[K] V => ∀ z, (cell s (L ∘ G) z).card ≤ p^u)
      (1 / (p : ℝ)^15001) := by
  apply (safe_fibres L hL s 750 (p^u)
    (by rw [hK]; exact Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) hp) hu)).weaken
  rw [hw, Nat.cast_pow, Nat.cast_pow]
  exact price_fibre (by exact_mod_cast hp : 2 ≤ (p : ℝ)) (by positivity)
    (d := d) (by exact_mod_cast hs) hd

omit [Fintype K] in
lemma rank_cost [FiniteDimensional K V] (hp : 1 ≤ p)
    (L : V →ₗ[K] W) (hL : Surjective L) (hw : Fintype.card W = p^2750)
    (hs : s.card ≤ p^2501) :
    Safe (fun G : V →ₗ[K] V => ∀ z, finrank K (span K
      (cell s (L ∘ G) z : Set V)) ≤ 1125) (1 / (p : ℝ)^15001) := by
  apply (safe_rank L hL s 1125).weaken
  rw [hw, Nat.cast_pow]
  exact price_moment (by exact_mod_cast hp : 1 ≤ (p : ℝ)) (by positivity)
    (d := 2501) (by exact_mod_cast hs) (by decide)

omit [Fintype V] [Fintype K] in
lemma prefix_cost (hp : 1 ≤ p)
    (L : V →ₗ[K] W) (hL : Surjective L) (hw : Fintype.card W = p^1500)
    (hs : s.card ≤ p^2501) :
    Safe (fun G : V →ₗ[K] V => Prefix p s (L ∘ G)) (1 / (p : ℝ)^201) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  apply Safe.mono ((safe_variance L hL s (t := (p : ℝ)^2721) (by positivity)).weaken
    (price_div (by exact_mod_cast hp : 1 ≤ (p : ℝ)) (d := 2501)
      (s := 201) (by exact_mod_cast hs) (by decide)))
  exact fun _ h => prefix_common hp hw h

lemma prefix_rare_cost (hp : 2 ≤ p) (hK : Fintype.card K = p)
    (L : V →ₗ[K] W) (hL : Surjective L) (hw : Fintype.card W = p^1500)
    (hs : s.card ≤ p^2470) :
    Safe (fun G : V →ₗ[K] V => Prefix p s (L ∘ G)) (1 / (p : ℝ)^15001) := by
  exact (cell_cost hp hK L hL hw (u := 999) hs (by decide) (by decide)).mono
    fun _ h => prefix_rare (le_trans (by decide : 1 ≤ 2) hp) h

end Erdos749.Trellis
