import Erdos749.InletStream

/-! A strict power of the logarithm at every sufficiently large
integer, including targets in the exceptional windows. -/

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

lemma Window.measure (h : Window e s) (ht : 2^(s-9) ≤ t) :
    scale e ≤ Nat.log 2 t := by
  have hh := Nat.log_mono_right (b:=2) ht
  rw [Nat.log_pow (by decide : 1 < (2:ℕ))] at hh
  have := h.spacing
  obtain ⟨_,_⟩ := h.comfort
  omega

lemma powered (e : ℕ) : (budget e)^4008 ≤ (scale e)^4007 := by
  unfold budget scale
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 4096 in
lemma Run.prefix_peak (h : Run S Z) (ht : 2^(S 0-9) ≤ t) (hx : x ≤ t) :
    (sumRep (stream Z) x)^4008 ≤ (Nat.log 2 t)^4007 := by
  obtain ⟨i,hl,hu⟩ := h.located ht
  have hi := (h.rep (i+1) (hx.trans_lt hu)).trans ((h.rises i).peak x)
  exact (Nat.pow_le_pow_left hi _).trans ((powered (epoch (S i))).trans
    (Nat.pow_le_pow_left ((h.live _).measure hl) _))

end Erdos749.Inlet
