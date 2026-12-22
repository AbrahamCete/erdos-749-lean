import Erdos749.AshCost

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
At octave j, the smallest retained class uses about t/(t-j+1)
columns. The total discrepancy is at most one quarter.
-/

open Fir (height stage Large)

def rank (t j : ℕ) := (t-j)/4+2
lemma modulus {T I : Finset ℕ} (ht : 32 ≤ t) (hj : j ≤ t)
    (hT : T.card = 2*2^j) (hi : I ⊆ T) :
    (I.card:ℝ) * loss (height t) ≤ 1/4 := by
  have he : I.card ≤ height t := by
    apply (card_le_card hi).trans
    rw [hT,Fir.height,stage]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hj)
  have hu : 0 < height t := by have := Fir.tall (t:=t) (by omega);omega
  have hh : (I.card : ℝ) ≤ height t := by exact_mod_cast he
  unfold loss
  field_simp
  linarith

end Erdos749.Ash
