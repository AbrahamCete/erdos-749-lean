import Erdos749.TrellisChance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
variable {Ω ι : Type} [Fintype Ω] {X : Ω → ℝ} {a b u t : ℝ}

def Light (X : Ω → ℝ) (b u : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (𝔼 w, exp (t * X w / b)) ≤ exp ((exp t - 1) * u / b)

lemma chord (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    exp (t * a / b) ≤ (exp t - 1) * a / b + 1 := by
  have he := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (0 : ℝ))
    (show 0 ≤ a / b from div_nonneg ha hb.le)
    (show 0 ≤ 1 - a/b from sub_nonneg.mpr (div_le_one_of_le₀ hab hb.le))
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero] at he
  convert he using 1 <;> ring_nf

lemma bounded_light [Nonempty Ω] (hb : 0 < b) (h : ∀ w, 0 ≤ X w ∧ X w ≤ b) :
    Light X b (𝔼 w, X w) := by
  intro t _
  refine (avg_le (fun w => chord hb (h w).1 (h w).2 t)).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_div,
    ← Finset.mul_expect]
  exact add_one_le_exp _

lemma Light.weaken (h : Light X b u) (hb : 0 < b) (hu : u ≤ a) :
    Light X b a := by
  intro t ht
  apply (h t ht).trans
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (one_le_exp_iff.mpr ht))) hb.le)

lemma Light.tail (h : Light X b u) (hb : 0 < b) (ht : 0 ≤ t) (z : ℝ) :
    Safe (fun w => X w ≤ z) (exp (((exp t - 1) * u - t*z)/b)) := by
  rw [sub_div, exp_sub]
  apply Safe.weaken (a := (𝔼 w, exp (t * X w / b)) / exp (t*z/b))
  · apply prob_markov (fun _ => (exp_pos _).le) (exp_pos _)
    intro w hw
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (not_le.mp hw).le ht) hb.le)
  · exact div_le_div_of_nonneg_right (h t ht) (exp_pos _).le

lemma real_prod_le (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (h i) ih (prod_nonneg fun j _ => hf j) ((hf i).trans (h i))

/-- Different tests may be used in different rows of this product. -/
lemma independent [Fintype ι] (f : ι → Ω → ℝ) (m : ι → ℝ)
    (hf : ∀ i, Light (f i) b (m i)) :
    Light (fun w : ι → Ω => ∑ i, f i (w i)) b (∑ i, m i) := by
  intro t ht
  have he (c : ℝ) (g : ι → ℝ) :
      exp (c * (∑ i, g i) / b) = ∏ i, exp (c * g i / b) := by
    simp only [div_eq_mul_inv, mul_sum, sum_mul, exp_sum]
  simp only [he]
  rw [avg_pi (fun i z => exp (t * f i z / b))]
  exact real_prod_le _ (fun _ => Finset.expect_nonneg (fun _ _ => (exp_pos _).le))
    (fun i => hf i t ht)

end Erdos749.Trellis
