import Erdos749.NarrowsSelf

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

abbrev Tuning (n : ℕ) := ∀ i, Turn (grain n i)
def tune (n : ℕ) (k : Key n) : Tuning n :=
  fun i => if hi : i ∈ sites n then if Guard n i then chart n k ⟨i,hi⟩ else 0 else 0

def cleanDigit (n i : ℕ) (a : Turn (grain n i)) (x : Word (grain n i)) :=
  ∃ U ∈ guide n (grain n i), x ∈ shift U a

def Attend (τ : Tuning n) (a b : ℕ) (X : Word (b-a)) :=
  ∀ i ∈ sites n, a ≤ i → i < b → cleanDigit n i (τ i) (digit (i-a) (grain n i) X.val)

end Erdos749.Narrows
