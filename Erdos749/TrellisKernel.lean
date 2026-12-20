import Erdos749.TrellisVariance

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
open Function
variable {K V W : Type} [Fintype W]

lemma small_prefix (s : Finset V) (f : V → W) (T : Finset W)
    {r : ℝ} (hr : 0 ≤ r) (h : T.card * variance s f ≤ r^2) :
    ∑ y ∈ T, loadAt s f y ≤ T.card * (s.card / (Fintype.card W : ℝ)) + r := by
  let g y := loadAt s f y - s.card / (Fintype.card W : ℝ)
  have hc : (∑ y ∈ T, g y)^2 ≤ r^2 := by
    refine le_trans ?_ h
    have hh := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) g
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => sq_nonneg _) (by positivity))
  have he : ∑ y ∈ T, g y ≤ r := by nlinarith
  simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul] at he
  linarith

variable [Field K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype (V →ₗ[K] V)]

lemma kernel_mean :
    (𝔼 G : V →ₗ[K] V, loadAt univ G 0) ≤ 2 := by
  have he (G : V →ₗ[K] V) : loadAt univ G 0 = ∑ y, tick (G y = G 0) := by
    rw [map_zero, tick_sum]
    rfl
  simp only [he, avg_sum]
  refine (sum_le_sum (s := univ) (fun y _ =>
    pair_bound (LinearMap.id (R := K) (M := V)) surjective_id 0 y)).trans ?_
  have h : (Fintype.card V : ℝ) ≠ 0 := by positivity
  norm_num [sum_add_distrib, tick, h]

omit [Fintype (V →ₗ[K] V)] in
lemma kernel_large [Fintype K] (G : V →ₗ[K] V) (hG : ¬Injective G) :
    (Fintype.card K : ℝ) ≤ loadAt univ G 0 := by
  rw [injective_iff_map_eq_zero] at hG
  push Not at hG
  obtain ⟨x, hx, hx'⟩ := hG
  let f (z : K) : cell univ G 0 := ⟨z • x, mem_cell.mpr ⟨mem_univ _, by simp [hx]⟩⟩
  have hf : Injective f :=
    fun _ _ he => smul_left_injective K hx' (congrArg (fun z : cell univ G 0 => z.val) he)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at h
  exact Nat.cast_le.mpr h

theorem safe_invertible [Fintype K] :
    Safe (fun G : V →ₗ[K] V => Injective G) (2 / Fintype.card K) := by
  refine Safe.weaken (a := (𝔼 G : V →ₗ[K] V, loadAt univ G 0) / Fintype.card K)
    ?_ (div_le_div_of_nonneg_right kernel_mean (by positivity))
  exact prob_markov (fun _ => Nat.cast_nonneg _) (by positivity) kernel_large

end Erdos749.Trellis
