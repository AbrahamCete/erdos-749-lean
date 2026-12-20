import Erdos749.TrellisTuples
import Erdos749.TrellisUniform

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Submodule Module Function
variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k : ℕ}
variable [Fintype V] [Fintype W] [Fintype (V →ₗ[K] V)]

def cell (s : Finset V) (f : V → W) (z : W) := s.filter fun u => f u = z

omit [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W] in
@[simp] lemma mem_cell {s : Finset V} {f : V → W} {z : W} {u : V} :
    u ∈ cell s f z ↔ u ∈ s ∧ f u = z := by simp [cell]

def collinear (K : Type) [Field K] [Module K V] (s : Finset V) (f : V → W)
    (k : ℕ) : ℝ :=
  ∑ x ∈ tuples K s k, tick (∃ z, ∀ i, f (x i) = z)

omit [AddCommGroup W] [Module K W] [Fintype W] [Fintype (V →ₗ[K] V)] in
lemma collinear_nonneg (s : Finset V) (f : V → W) : 0 ≤ collinear K s f k :=
  sum_nonneg fun _ _ => tick_nonneg _

omit [AddCommGroup W] [Fintype W] [Module K W] [Fintype (V →ₗ[K] V)] in
lemma inside (s : Finset V) (f : V → W) (z : W) :
    ((tuples K (cell s f z) k).card : ℝ) ≤ collinear K s f k := by
  rw [collinear, tick_sum]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨h, hx⟩ := mem_tuples.mp hx
  simp only [mem_filter]
  exact ⟨mem_tuples.mpr ⟨fun i => (mem_cell.mp (h i)).1, hx⟩, z,
    fun i => (mem_cell.mp (h i)).2⟩

lemma moment (L : V →ₗ[K] W) (hL : Surjective L) (s : Finset V) (k : ℕ) :
    (𝔼 G : V →ₗ[K] V, collinear K s (L ∘ G) k) ≤
      (s.card : ℝ) ^ k * ((Fintype.card W : ℝ) / (Fintype.card W : ℝ) ^ k) := by
  unfold collinear
  rw [avg_sum]
  refine (sum_le_sum (s := tuples K s k) (fun x hx =>
    tuple_same L hL (mem_tuples.mp hx).2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h : ((tuples K s k).card : ℝ) ≤ s.card ^ k := by exact_mod_cast tuples_upper _
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma safe_rank [FiniteDimensional K V] (L : V →ₗ[K] W) (hL : Surjective L)
    (s : Finset V) (k : ℕ) :
    Safe (fun G : V →ₗ[K] V => ∀ z, finrank K (span K
      (cell s (L ∘ G) z : Set V)) ≤ k)
      ((s.card : ℝ) ^ (k+1) * ((Fintype.card W : ℝ) / (Fintype.card W : ℝ) ^ (k+1))) := by
  apply Safe.weaken (a := (𝔼 G : V →ₗ[K] V, collinear K s (L ∘ G) (k+1)) / 1)
  · apply prob_markov (fun _ => collinear_nonneg ..) (by norm_num)
    intro G hG
    push Not at hG
    obtain ⟨z, hz⟩ := hG
    exact le_trans (by exact_mod_cast card_pos.mpr (tuples_nonempty hz))
      (inside s (L ∘ G) z)
  · rw [div_one]
    exact moment L hL s _

lemma safe_fibres [Fintype K] (L : V →ₗ[K] W) (hL : Surjective L)
    (s : Finset V) (k B : ℕ) (hB : Fintype.card K ^ k ≤ B) :
    Safe (fun G : V →ₗ[K] V => ∀ z, (cell s (L ∘ G) z).card ≤ B)
      (((s.card : ℝ) ^ k * ((Fintype.card W : ℝ) / (Fintype.card W : ℝ) ^ k)) /
        ((B : ℝ)^k / 2^k)) := by
  have hp : 0 < B := lt_of_lt_of_le (pow_pos Fintype.card_pos _) hB
  apply Safe.weaken (a := (𝔼 G : V →ₗ[K] V, collinear K s (L ∘ G) k) /
    ((B : ℝ)^k / 2^k))
  · apply prob_markov (fun _ => collinear_nonneg ..) (by positivity)
    intro G hG
    push Not at hG
    obtain ⟨z, hz⟩ := hG
    apply le_trans _ (inside s (L ∘ G) z)
    rw [div_le_iff₀ (by positivity), mul_comm _ (2 ^ k)]
    exact_mod_cast tuples_lower hB hz.le
  · exact div_le_div_of_nonneg_right (moment L hL s _) (by positivity)

end Erdos749.Trellis
