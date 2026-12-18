import Erdos749.FourthUpper

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

open Erdos749.Trap.Flag

/-!
For cap below four, one residue level suffices at the optimal scale.
A Sidon packet of size t²/d in [0,t⁴) must use many residues modulo
(16dt)² because a nonzero difference has multiplicity at most two.
-/

def budget (d t : ℕ) := t / (512*d^2)

def modulus (d t : ℕ) := radix 0 (d*t)

lemma modulus_eq (d t : ℕ) : modulus d t = (16*d*t)^2 := by
  simp [modulus,radix,radixExp,root,mul_assoc]

lemma little (hv : Alphabet V (modulus d t) (d*t)) (hm : 0 < V.card)
    (hb : 2*modulus d t*(d*t) ≤ root (d*t) ^ alphabetExp 0 * V.card)
    (hd : 0 < d) (ht : 0 < t)
    (h : Flag.avoids F V (modulus d t) (budget d t)) :
    modCount F (modulus d t) ≤ 256*d*t*budget d t := by
  have hp : 0 < modulus d t := by rw [modulus_eq]; positivity
  have hh := Flag.growth h hv hp 0
  rw [pow_one,pow_zero] at hh
  have hs : modCount F 1 ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact (Nat.mod_one x).trans (Nat.mod_one y).symm
  have hu : 2 * modulus d t ≤ 256*d*t * V.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d*t by positivity)
    refine hb.trans ?_
    rw [alphabetExp,pow_zero,root]
    apply le_of_eq
    ring
  apply Nat.le_of_mul_le_mul_right _ hm
  refine hh.trans ((Nat.mul_le_mul_right _ hs).trans ?_)
  rw [one_mul,mul_right_comm (256*d*t)]
  exact Nat.mul_le_mul_right _ hu

end Erdos749.Trap.Fourth
