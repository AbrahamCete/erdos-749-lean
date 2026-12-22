import Erdos749.DeltaBill

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Uniformly near the information-theoretic minimum on both
arms, with arbitrary history-dependent translations, for all
scales at a fixed depth and tolerance. -/

variable {h : ℕ}

abbrev Orient (M : ℕ) := ∀ i : ℕ, ZMod (M^i) → ZMod M

def Robust (D E : Finset (Circle p n)) (d h : ℕ) :=
  ∀ f g : Orient (period p n),
    let U := stack D f d
    let V := stack E g d
    h*U.card ≤ (h+1)*(p^n)^d ∧ h*V.card ≤ (h+1)*(p^n)^d ∧
    period p n ^ d ≤ U.card*V.card ∧
    Covers V U ∧ Bound U U (2^d) ∧ Bound V U ((p^2+p+1)^d) ∧
    Arms U V ((8*p^4)^d)

theorem column (hp : 5 ≤ p) (hn : 3 ≤ n) (hd : d*(h+1) ≤ p) :
    ∃ D E : Finset (Circle p n), Robust D E d h := by
  have hp' : 2 ≤ p := by omega
  have hq : p ≤ p^n := Nat.le_self_pow (by omega) _
  have hl : 5*p^2 ≤ p^n := by
    refine le_trans (Nat.mul_le_mul_right _ hp) ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hn
  obtain ⟨D,E,hu,hv,_,hm,hD,_,ha⟩ := delta hp (by omega) hl
  refine ⟨D,E,?_⟩
  intro f g
  have hb := ha.stack f g d
  refine ⟨?_,?_,volume hb.cover,hb.cover,stack_bound hD f f d,
    stack_bound hm g f d,hb⟩
  · rw [stack_size]; exact bill hp' hd (bill_left hp' hq hu)
  rw [stack_size]; exact bill hp' hd (bill_right hp' hv)

omit [Fact p.Prime] in
theorem columns (d h : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ≤ 2*(d*(h+1)+4) ∧
      ∀ n : ℕ, 3 ≤ n → ∃ D E : Finset (Circle p n), Robust D E d h := by
  obtain ⟨p,hp,hl,hr⟩ := Nat.exists_prime_lt_and_le_two_mul (d*(h+1)+4) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,by omega,hr,fun _ hn => column (by omega) hn (by omega)⟩

end Erdos749.Delta
