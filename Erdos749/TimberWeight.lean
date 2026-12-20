import Erdos749.TimberMarks

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

lemma inverse_square (n : ℕ) : ∑ i ∈ range n, 1 / (((i:ℝ)+1)^2) ≤ 2 := by
  let f (i : ℕ) := 2/((i:ℝ)+1)
  have he (i : ℕ) : 1/(((i:ℝ)+1)^2) ≤ f i - f (i+1) := by
    unfold f
    push_cast
    field_simp
    linarith
  apply (sum_le_sum (s := range n) (fun i _ => he i)).trans
  rw [sum_range_sub']
  unfold f
  simp
  positivity

lemma inverse_gap (n : ℕ) : ∑ i ∈ range n, 1 / (((n-i:ℕ):ℝ)^2) ≤ 2 := by
  refine le_trans (b := ∑ j ∈ range n, 1 / (((j:ℝ)+1)^2)) ?_ (inverse_square n)
  rw [← sum_range_reflect (fun j => 1/(((j:ℝ)+1)^2))]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  rw [← Nat.cast_add_one,show n-1-i+1=n-i by have := mem_range.mp hi;omega]

lemma exp_surplus {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) : exp x - 1 ≤ 2*x := by
  have he := exp_bound_div_one_sub_of_interval hx (by linarith)
  apply sub_le_iff_le_add.mpr
  apply he.trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

def extra (S : Finset ℕ) (x y : Label) : ℝ := (choices S x y:ℝ)^8-1

lemma extra_nonneg (S : Finset ℕ) (x y : Label) : 0 ≤ extra S x y := by
  have h : (1:ℝ) ≤ choices S x y := by exact_mod_cast (choices_bounds S x y).1
  exact sub_nonneg.mpr (one_le_pow₀ h)

lemma expected_extra (S : Finset ℕ) (hc : 0 < c) (hr : 0 < r)
    (hk : S.card*2048*r^2 ≤ c) (y : Label) :
    (𝔼 f : DrawInk S c, extra S (label S c f) y) ≤ 1/(4*(r:ℝ)^2) := by
  have hn : Nonempty (Fin c) := ⟨⟨0,hc⟩⟩
  have h : (S.card:ℝ)*2048*r^2 ≤ c := by exact_mod_cast hk
  let t : ℝ := S.card*(256/c)
  have ht : t*(8*r^2) ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hp : 0 ≤ t := by unfold t; positivity
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hl : t ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h1) hp]
  unfold extra
  rw [expect_sub_distrib,expect_const univ_nonempty]
  refine (sub_le_sub (expectation S hc y) (le_refl 1)).trans ?_
  apply (exp_surplus hp hl).trans
  rw [le_div_iff₀ (by positivity)]
  linarith


def harm (S : Finset ℕ) (g : ℕ → Label) (n : ℕ) (x : Label) :=
  ∑ l ∈ range n, extra S x (g l)/(((n-l:ℕ):ℝ)^2)

lemma weighted_choice (S : Finset ℕ) (hc : 0 < c) (hr : 0 < r)
    (hk : S.card*2048*r^2 ≤ c) (g : ℕ → Label) (n : ℕ) :
    ∃ x : Label, (∀ i, x i < c) ∧ harm S g n x ≤ 1/(2*(r:ℝ)^2) := by
  have hn : Nonempty (Fin c) := ⟨⟨0,hc⟩⟩
  have he : (𝔼 f : DrawInk S c, harm S g n (label S c f)) ≤ 1/(2*(r:ℝ)^2) := by
    unfold harm
    rw [avg_sum (f := fun f l => extra S (label S c f) (g l) / (((n-l:ℕ):ℝ)^2))]
    apply le_trans (b := 1/(4*(r:ℝ)^2) * ∑ l ∈ range n, 1 / (((n-l:ℕ):ℝ)^2))
    · rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [← expect_div,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (expected_extra S hc hr hk (g i)) (by positivity)
    apply (mul_le_mul_of_nonneg_left (inverse_gap n) (by positivity)).trans
    exact le_of_eq (by ring)
  obtain ⟨f,_,hf⟩ := exists_le_of_expect_le univ_nonempty he
  refine ⟨label S c f,fun i => ?_,hf⟩
  unfold label
  split
  · exact Fin.isLt _
  exact hc

end Erdos749.Timber
