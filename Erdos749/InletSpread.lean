import Erdos749.InletRenew

/-! Initial and running coverage, from the first high template shell
onward. No loss is incurred for the number of shells. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

def lit (A : Set ℕ) (s e : ℕ) := ∀ i ≤ span e,
  #(misses A (2^s) (2^(s+i))) * amp e ≤ 2^15*2^(s+i)

variable [Fact P.Prime] {a : ZMod P × ZMod P}
    {F : ℕ → Finset (ZMod P)} {Z : Finset ℕ}

lemma cover (D : Production e R c) (h : Window e s)
    (ho : Opening e s P D.dawn m k) (hF : ∀ x y, Page.Covers (F x) (F y))
    (hz : load D.cast D.dawn a F ∩ range (endAt s e) ⊆ Z) :
    lit (↑Z) s e := by
  have : NeZero D.dawn := ⟨(lt_of_lt_of_le (Nat.two_pow_pos _) D.early).ne'⟩
  intro i hi
  have hs : 5*D.dawn*P ≤ 2^s := by
    rw [mul_assoc, mul_comm D.dawn]
    exact (Nat.mul_le_mul_right _ (by decide : 5 ≤ 16)).trans ho.low
  have hd : P*D.dawn ≤ 2^s := by have := ho.low; omega
  have hu : 2^(s+i) ≤ D.dawn*2^(i+9)*P := by
    rw [pow_add]
    refine le_trans (Nat.mul_le_mul_right _ ho.high) ?_
    rw [pow_add (2:ℕ) i,show (2:ℕ)^9=512 by decide]
    exact le_of_eq (by ring)
  have hw : 2^(s+i) ≤ endAt s e := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hi _)
  have hl : i+9 ≤ D.length := by
    have := D.long
    obtain ⟨_,_⟩ := h.comfort
    unfold span at hi
    omega
  refine le_trans (Nat.mul_le_mul_right _ (transport hF hz hs hu hw)) ?_
  rw [mul_assoc]
  refine le_trans (Nat.mul_le_mul_left P (past D hl)) ?_
  calc
    _ = (48*2^9)*(P*D.dawn)*2^i := by rw [pow_add]; ring
    _ ≤ 2^15*2^s*2^i := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hd)
    _ = _ := by rw [pow_add, mul_assoc]

end Erdos749.Inlet
