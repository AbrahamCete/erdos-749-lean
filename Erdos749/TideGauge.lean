import Erdos749.TidePass
import Erdos749.TideShifts

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
def load (A : Set ℕ) (M n : ℕ) : ℕ :=
  ∑ i ∈ range M, sumRep A (n-i)

/-- Every fixed fractional observation window, away from the origin,
has a positive lower mean of the representation function. -/
def Broad (A : Set ℕ) (c : ℝ) :=
  ∀ T : ℕ, 0 < T → ∀ᶠ N in atTop,
    ∀ n < N, 4*(N/T) ≤ n → c * (N/T : ℕ) ≤ (load A (N/T) n : ℝ)

def dark (B : Set ℕ) (N : ℕ) := (range N).filter (· ∉ B+B)

lemma roll (A : Set ℕ) (hr : M ≤ n) (hn : n < N) :
    ‖blur M (pulse A N) (n : Loop N)‖ = load A M n / (M : ℝ) := by
  have he (j : ℕ) (hj : j ∈ range M) :
      pulse A N ((n : Loop N)-j) = (sumRep A (n-j) : ℂ) := by
    have := mem_range.mp hj
    rw [← Nat.cast_sub (by omega)]
    exact first (by omega)
  rw [blur, sum_congr rfl he, ← Nat.cast_sum,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  rfl

lemma lost (hl : L ≤ n) (hd : n ∉ raise A L + raise A L) : load A L n = 0 := by
  apply sum_eq_zero
  intro i hi
  have hx := mem_range.mp hi
  by_contra hn
  have h := cover hx (sumRep_pos.mp (Nat.pos_of_ne_zero hn))
  rw [Nat.sub_add_cancel (by omega)] at h
  exact hd h

end Erdos749.Tide
