import Erdos749.CedarYield

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

open Real

variable {c : Config} {S T : Shell c} {l u v : Leaf} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! A concrete superlinear exponent in the logarithm of the cap. -/

def forest (R : ℕ) (hR : 32 ≤ R) : Config :=
  ⟨2^(R^74), R^74, Nat.pow_le_pow_right (by decide : 0 < 2)
      ((show 5 ≤ R by omega).trans (Nat.le_self_pow (by decide) _)),
    ⟨_,rfl⟩, Nat.succ_le_of_lt (by positivity)⟩

lemma forest_power (hR : 32 ≤ R) : (forest R hR).R = 2^(R^148) := by
  change (2^(R^74))^(R^74) = _
  rw [← pow_mul,← pow_add]

def scheme (R : ℕ) (hR : 32 ≤ R) : Plan (boost (forest R hR)) where
  h := R*R^73
  L := (R^4)^18
  B := R^16 + R^73
  Q := R^73
  qp := by positivity
  pow := by
    change 2^(R^74)=_
    rw [show R^74 = R*R^73 by rw [pow_succ']]
  code := Classical.choice (Code.exists_code hR (R^73))

lemma balanced (hR : 32 ≤ R) : Balance (scheme R hR) R := by
  have hp : 0 < R := by omega
  have h1 : 5 ≤ R^73 := (show 5 ≤ R by omega).trans (Nat.le_self_pow (by decide) _)
  have h2 := Nat.le_mul_of_pos_left (R^73) hp
  have h3 : R^16 ≤ R^73 := Nat.pow_le_pow_right hp (by decide)
  constructor <;> simp only [scheme,boost,forest]
  · rw [show R^74 = R*R^73 by rw [pow_succ']];omega
  · omega
  · exact h1
  · exact h2
  · omega
  · rw [← pow_mul,← pow_succ']

theorem scheme_cap (hR : 32 ≤ R) : (scheme R hR).cap ≤ 2^(128*R^147) := by
  apply (balanced hR).cap.trans_eq
  simp only [scheme]
  rw [mul_assoc 128,← pow_succ',← pow_add]

lemma forest_rate (hR : 32 ≤ R) :
    1/2 - 1/(2:ℝ)^(R^148) < Canopy.rate (forest R hR) := by
  rw [Canopy.rate,forest_power,sub_lt_sub_iff_left]
  push_cast
  apply one_div_lt_one_div_of_lt (by positivity)
  have hh : 0 < (2:ℝ)^(R^148) := by positivity
  linarith

theorem scale_bound (hR : 32 ≤ R) (hn : 2^(128*R^147) ≤ n) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*n) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(2:ℝ)^(R^148)) ≤
        ((Erdos749.box A N).card : ℝ) :=
  power_growth ((scheme_cap hR).trans hn) (forest_rate hR)

end Erdos749.Cedar
