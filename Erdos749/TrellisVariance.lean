import Erdos749.TrellisMoments

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
open Function
variable {K V W : Type} [Fintype W]

def loadAt (s : Finset V) (f : V → W) (z : W) : ℝ := (cell s f z).card

lemma totals (s : Finset V) (f : V → W) (g : W → ℝ) :
    ∑ z, loadAt s f z * g z = ∑ x ∈ s, g (f x) := by
  rw [← sum_fiberwise s f (fun x => g (f x))]
  apply sum_congr rfl
  intro z _
  have hh : ∑ x ∈ s with f x = z, g (f x) = ∑ _x ∈ s with f _x = z, g z := by
    exact sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2
  rw [hh, sum_const, nsmul_eq_mul]
  rfl

lemma load_total (s : Finset V) (f : V → W) : ∑ z, loadAt s f z = s.card := by
  simpa using totals s f (fun _ => 1)

lemma energy (s : Finset V) (f : V → W) :
    ∑ z, loadAt s f z ^ 2 = ∑ x ∈ s, ∑ y ∈ s, tick (f y = f x) := by
  simp only [sq, tick_sum]
  exact totals s f (loadAt s f)

def variance (s : Finset V) (f : V → W) : ℝ :=
  ∑ z, (loadAt s f z - s.card / (Fintype.card W : ℝ)) ^ 2

lemma variance_nonneg (s : Finset V) (f : V → W) : 0 ≤ variance s f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma expand_variance [Nonempty W] (s : Finset V) (f : V → W) :
    variance s f =
      (∑ x ∈ s, ∑ y ∈ s, tick (f y = f x)) - (s.card : ℝ)^2 / Fintype.card W := by
  unfold variance
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    load_total, energy, sum_const, nsmul_eq_mul, card_univ]
  have : (Fintype.card W : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype (V →ₗ[K] V)]

lemma pair_bound (L : V →ₗ[K] W) (hL : Surjective L) (x y : V) :
    (𝔼 G : V →ₗ[K] V, tick (L (G y) = L (G x))) ≤
      tick (y = x) + 1 / (Fintype.card W : ℝ) := by
  by_cases he : y = x
  · subst y
    simp
  rw [tick_not he, zero_add]
  have h := prob_single L hL (sub_ne_zero.mpr he) 0
  simpa only [prob, map_sub, sub_eq_zero] using h.le

lemma average_variance (L : V →ₗ[K] W) (hL : Surjective L) (s : Finset V) :
    (𝔼 G : V →ₗ[K] V, variance s (L ∘ G)) ≤ s.card := by
  simp only [expand_variance, Finset.expect_sub_distrib, Fintype.expect_const,
    avg_sum, comp_apply]
  apply sub_le_iff_le_add.mpr
  refine (sum_le_sum (s := s) (fun x _ => sum_le_sum (s := s)
    (fun y _ => pair_bound L hL x y))).trans ?_
  have h : ∀ x ∈ s, (∑ y ∈ s, tick (y = x)) = 1 := by
    intro x hx
    simp [tick, hx]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_congr rfl h]
  exact le_of_eq (by ring)

lemma safe_variance (L : V →ₗ[K] W) (hL : Surjective L) (s : Finset V)
    {t : ℝ} (ht : 0 < t) :
    Safe (fun G : V →ₗ[K] V => variance s (L ∘ G) ≤ t) (s.card / t) := by
  apply Safe.weaken (a := (𝔼 G : V →ₗ[K] V, variance s (L ∘ G)) / t)
  · exact prob_markov (fun _ => variance_nonneg ..) ht fun _ h => (not_le.mp h).le
  · exact div_le_div_of_nonneg_right (average_variance L hL s) ht.le

end Erdos749.Trellis
