import Erdos749.BasinBend

/-! Charges at a join. Only the good tail of the preceding set can
still contribute an old sum once the next set has appeared. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

def chargeFactor (c : ℕ) := 2+18432*(2^1032*c)

structure Ready (e c C : ℕ) : Prop where
  previous : paid e c C
  strong : 216*C+18432 ≤ 2^(e/4)
  large : 16384 ≤ e
  mild_big : chargeFactor c ≤ mild e

lemma ready_late (c C : ℕ) : ∀ᶠ e in atTop, Ready e c C := by
  filter_upwards [eventually_paid c C,
    eventually_ge_atTop (16384:ℕ), eventually_ge_atTop (16*chargeFactor c),
    eventually_ge_atTop (4*(216*C+18432) : ℕ)] with e h he hf hg
  exact ⟨h,le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    ((mul_comm _ _).le.trans hg)) Nat.lt_two_pow_self.le,he,
    (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr ((mul_comm _ _).le.trans hf)⟩

lemma Ready.strong_cost (h : Ready e c C) :
    selfCost C e + tailCost e + tailCost e ≤ Inlet.budget e := by
  calc
    _ = (216*C+18432)*arcCap e := by unfold selfCost tailCost; ring
    _ ≤ _ := Power.mul h.strong (le_refl (2^(1001*e+e/2))) (show
      e/4 + (1001*e+e/2) ≤ 1001*e+3*e/4 by omega)

lemma Ready.spare (h : Ready e c C) : mild e * Inlet.budget e ≤ scale e := by
  have he := h.large
  have hm : mild e ≤ 2^(e/4) := le_trans (show mild e ≤ 10000*(e/4) by unfold mild; omega)
    (amp_big (e:=e/4) (by omega))
  exact Power.mul hm (le_refl (2^(1001*e+3*e/4))) (show e/4+(1001*e+3*e/4) ≤ 1002*e by omega)

lemma Ready.early_cost (h : Ready e c C) (o : Opening e s P K m k) (v : Window e s) :
    mild e * (Inlet.budget e + selfCost C e + cross m c e + cross m c e) ≤
      chargeFactor c * scale e := by
  have hm := Nat.mul_div_le (c*m) (mild e)
  have hc : c*m ≤ (2^1032*c)*scale e := by
    rw [mul_comm (2^1032),mul_assoc]
    exact Nat.mul_le_mul_left c (o.depth.trans v.hi.le)
  calc
    _ = mild e * Inlet.budget e + mild e * selfCost C e +
        18432 * (mild e * (c*m / mild e)) := by unfold cross; ring
    _ ≤ scale e + scale e + 18432*((2^1032*c)*scale e) := by
      have hh := h.strong_cost
      exact Nat.add_le_add (Nat.add_le_add h.spare ((Nat.mul_le_mul_left _
        (show selfCost C e ≤ Inlet.budget e by omega)).trans h.spare))
        (Nat.mul_le_mul_left _ (hm.trans hc))
    _ = _ := by rw [chargeFactor,add_mul,mul_assoc 18432,two_mul]

end Erdos749.Basin
