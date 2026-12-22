import Erdos749.FaultAvoid
import Erdos749.FaultOutlier

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
/-- The order-eight instance has an explicit, scale-independent budget
of 62. The tower need not be a radix tower. -/
theorem eight (h : ∀ t, ways F F t ≤ 8) (W : Tower F) (m : ℕ) :
    ∑ i ∈ range m, lost W i/2^i ≤ 62 := by
  apply (projection (height_le.mpr h) W m).trans
  rw [show budget 8 = 62 by decide]
  norm_num

/-- At ordered cap eight the obstruction applies even to positive
ordinary lower density, not only to a full sumset. -/
theorem eight_residues {A : Set ℕ} (hc : ∀ t, sumRep A t ≤ 8)
    (hd : 0 < (A+A).lowerDensity) :
    ∀ᶠ n in atTop, ∃ i, 2^i ≤ n ∧ 2^(n/2^67+(n-2^i)) <
      (residues (box A (4^n)) (n-2^i)).card := by
  have hh := mandatory_residues (abundant_of_density hd) hc
  rwa [show constant 8 = 2^67 by decide] at hh

end Erdos749.Fault
