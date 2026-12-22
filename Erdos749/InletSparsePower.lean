import Erdos749.InletSparse

/-! A uniform exponent for the upper tail of the prefix errors. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

set_option exponentiation.threshold 2048 in
lemma Run.sparse (h : Run S Z) :
    ∀ᶠ n in atTop, #(eclipses (stream Z) n)^1002 ≤ (2^1047)^1002*n := by
  filter_upwards [eventually_ge_atTop (S 0),
    eventually_ge_atTop (threshold (S 0 + 2048))] with n hn ht
  have hw := epoch_window (by omega : 2048 ≤ S 0+2048) ht
  have ha : S 0 ≤ amp (epoch n) :=
    (show S 0 ≤ epoch n by have := threshold_le ht; omega).trans Nat.lt_two_pow_self.le
  have hh : S 0+2^1046*amp (epoch n) ≤ 2^1047*amp (epoch n) := by
    refine (Nat.add_le_add_right ha _).trans ?_
    rw [← one_add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply (Nat.pow_le_pow_left ((h.tally hn).trans hh) 1002).trans
  rw [mul_pow,← scale_id]
  exact Nat.mul_le_mul_left _ (by have := hw.spacing; omega)

lemma Run.bound (h : Run S Z) :
    ∀ᶠ N in atTop, ∀ t ≤ N, (sumRep (stream Z) t)^4008 ≤ (Nat.log 2 N)^4007 :=
  (eventually_ge_atTop (2^(S 0-9))).mono fun _ ht _ hx => h.prefix_peak ht hx

end Erdos749.Inlet
