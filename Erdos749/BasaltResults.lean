import Erdos749.BasaltPressure
import Erdos749.BasaltUnlinked

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

/-- The order-eight instance with an explicit positive fraction of cuts,
simultaneously for all common steps and hence for ordinary low digits. -/
theorem eight_residues {A : Set ℕ}
    (hc : ∀ᶠ t in atTop, sumRep A t ≤ 8) (ha : 0 < (A+A).lowerDensity) :
    ∀ᶠ n in atTop, n/54 ≤
      #((range (n+1)).filter fun r =>
        2^(n-r+n/108) < (residues (box A (4^n)) (n-r)).card) := by
  filter_upwards [eight hc ha] with n hn
  refine hn.trans (card_le_card ?_)
  intro r hr
  exact mem_filter.mpr ⟨(mem_filter.mp hr).1,
    (mem_filter.mp hr).2.residues (box_range ..)⟩

end Erdos749.Basalt
