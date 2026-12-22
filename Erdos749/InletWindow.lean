import Erdos749.InletPassage

/-! Scale bookkeeping for placing a high template after a prescribed
finite history. All lengths are in bits. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

def span (e : ℕ) := scale e / 4
def budget (e : ℕ) := 2^(1001*e+3*e/4)
def endAt (s e : ℕ) := 2^(s+span e)
def before (s e : ℕ) := 2^(s-32*amp e)

structure Window (e s : ℕ) : Prop where
  start : 2048 ≤ e
  lo : 2^30 * scale e ≤ s
  hi : s < 2^1032 * scale e

lemma base_room (he : 2048 ≤ e) : 1024*amp e ≤ scale e := by
  exact Power.mul (le_refl (2^10)) (le_refl (2^e)) (show 10+e ≤ 1002*e by omega)

lemma amp_big (he : 2048 ≤ e) : 10000*e ≤ amp e := Key.delay_floor he

lemma Window.spacing (h : Window e s) : 10^9*scale e ≤ s :=
  (Nat.mul_le_mul_right _ (show (10:ℕ)^9 ≤ 2^30 by decide)).trans h.lo

lemma Window.comfort (h : Window e s) : 20480000 ≤ amp e ∧ 1024*amp e ≤ scale e := by
  have := h.start
  exact ⟨le_trans (by omega) (amp_big h.start),base_room h.start⟩

lemma budget_fits (he : 2048 ≤ e) : budget e ≤ 2^(amp e) := by
  have := amp_big he
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)

lemma budget_mono (h : e ≤ n) : budget e ≤ budget n := by
  unfold budget
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma room_arc (he : 2048 ≤ e) : arcCap e ≤ 2^(amp e) :=
  le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 1001*e+e/2 ≤ 1001*e+3*e/4 by omega)) (budget_fits he)

structure Opening (e s P K m k : ℕ) : Prop where
  clock : Clock P K m k (amp e) (2*endAt s e)
  depth : m ≤ s
  low : 16*(P*K) ≤ 2^s
  high : 2^s ≤ 512*(P*K)
  exact_scale : s ≤ 2*(m+k)+9

end Erdos749.Inlet
