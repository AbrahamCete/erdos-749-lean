import Erdos749.FirCost

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Transfer a mean-square fibre defect into a bound for arbitrary
tests. The test can see the chosen coefficients.
-/

open Fintype (card)
variable {U V X : Type} [Fintype U] [Fintype V] [Fintype X]

def lamp {V : Type} [DecidableEq V] (x z : V) : ℝ := if x=z then 1 else 0

lemma point [DecidableEq V] (x : V) :
    (𝔼 z : V, lamp x z) = 1/(card V:ℝ) := by
  simp [expect_eq_sum_div_card,lamp]

lemma atom [DecidableEq V] (x : V) (f : V → ℝ) :
    ∑ z, lamp x z * f z = f x := by simp [lamp,ite_mul]

variable [DecidableEq V]

def density (g : X → V) (z : V) := 𝔼 x : X, lamp (g x) z

lemma evaluate (g : X → V) (f : V → ℝ) :
    ∑ z, density g z * f z = 𝔼 x, f (g x) := by
  simp only [density,expect_mul,← expect_sum_comm,atom]

def bias (g : X → V) := ∑ z, (density g z - 1/(card V:ℝ))^2

lemma bias_nn (g : X → V) : 0 ≤ bias g :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma collision [Nonempty X] [Nonempty V] (g : X → V) :
    bias g = (𝔼 x, 𝔼 y, lamp (g y) (g x)) - 1/(card V:ℝ) := by
  have he : ∑ z, density g z = 1 := by
    simpa [expect_const univ_nonempty] using evaluate g (fun _ => 1)
  have hc : ∑ z, density g z ^2 = (𝔼 x, 𝔼 y, lamp (g y) (g x)) := by
    simpa only [sq,density] using evaluate g (density g)
  have hp : (0:ℝ) < card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [bias]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul,sum_const,card_univ,nsmul_eq_mul,he,hc]
  field_simp
  ring

lemma bound [Nonempty V] {f : V → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (g : X → V)
    (ε : ℝ) :
    2*ε*((𝔼 x, f (g x)) - 𝔼 z, f z) ≤ card V * bias g + ε^2 := by
  have hp : (0:ℝ) < card V := Nat.cast_pos.mpr Fintype.card_pos
  have he (z) :
      2*ε*((density g z - 1/(card V:ℝ))*f z) ≤
        (card V:ℝ)*(density g z - 1/(card V:ℝ))^2 + ε^2/(card V:ℝ) := by
    have hh := sq_nonneg ((card V:ℝ)*(density g z - 1/(card V:ℝ)) - ε*f z)
    have hj : (f z)^2 ≤ 1 := by nlinarith [(hf z).1,(hf z).2]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith only [hh,mul_le_mul_of_nonneg_left hj (sq_nonneg ε)]
  have hh := sum_le_sum (s:=univ) (fun z _ => he z)
  simp only [← Finset.mul_sum,sub_mul,sum_sub_distrib,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,evaluate,mul_div_cancel₀ _ hp.ne'] at hh
  rw [expect_eq_sum_div_card (univ : Finset V), card_univ,div_eq_mul_inv]
  simpa only [one_div,mul_comm (card V:ℝ)⁻¹,bias] using hh

lemma one_test [Nonempty U] (f : U → ℝ) : ∃ x, f x ≤ 𝔼 i, f i := by
  obtain ⟨x,_,hx⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨x,le_expect univ_nonempty hx⟩

theorem distinguish [Nonempty U] [Nonempty X] [Nonempty V]
    (G : U → X → V) {ε : ℝ} (he : 0 < ε)
    (hg : (card V:ℝ) * (𝔼 a, bias (G a)) ≤ ε^2)
    (f : U → V → ℝ) (hf : ∀ a z, 0 ≤ f a z ∧ f a z ≤ 1) :
    ∃ x : X, (𝔼 a, f a (G a x)) ≤ (𝔼 a, 𝔼 z, f a z) + ε := by
  obtain ⟨x,hx⟩ := one_test (fun x => 𝔼 a, f a (G a x))
  refine ⟨x,hx.trans ?_⟩
  rw [expect_comm]
  have ht := expect_le_expect (s:=univ) (fun a _ => bound (hf a) (G a) ε)
  rw [← mul_expect,expect_sub_distrib,expect_add_distrib,← mul_expect,
    expect_const univ_nonempty] at ht
  apply le_of_mul_le_mul_left _ he
  linarith only [ht,hg]

end Erdos749.Ash
