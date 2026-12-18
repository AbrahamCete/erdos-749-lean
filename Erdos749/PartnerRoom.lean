import Erdos749.PartnerPotential

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The numerical slack required in a single scale. Here L² is its
width, r is the number of new elements, and z,y are weights for the
mixed and self potentials respectively. -/

structure room (p c d g k y z r L : ℕ) : Prop where
  size : 0 < L
  cap : 0 < k
  space : 4*(2*r+c*L) ≤ L^2
  damp : 16*z*r*c ≤ L
  pair : 16*r*z^2*d*2^(p+1)*(L^2)^p ≤ z^(k+1)
  self : 100*r ≤ (1+y)^g
  step : 100*y*r^2 ≤ L^2

def price (g p : ℕ) := 2*g + (4*g+2)*p + 1

def factor (c d p : ℕ) := 512 + 64*c + 128*d*2^(p+1)

def length (l u r : ℕ) := l*(l*u)*r

lemma allowance (hg : 0 < g) (hl : 1 ≤ l) (u p : ℕ) :
    l * (u^(2*g)) * ((length l u (u^(2*g)))^2)^p ≤ (l*u)^(2*g+(4*g+2)*p) := by
  have he : length l u (u^(2*g)) = l^2*u^(2*g+1) := by
    rw [length,pow_succ]
    ring
  rw [he,mul_pow,← pow_mul,← pow_mul,mul_pow,← pow_mul,← pow_mul,mul_pow]
  have ht : 1+2*2*p ≤ 2*g+(4*g+2)*p := by nlinarith
  have hv := Nat.pow_le_pow_right hl ht
  rw [pow_add l 1,pow_one] at hv
  rw [pow_add u]
  exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ hv)

lemma format (hg : 0 < g) (hu : 0 < u) (p c d : ℕ) :
    room p c d g (price g p) (100*u^2) (factor c d p*u) (u^(2*g))
      (length (factor c d p) u (u^(2*g))) := by
  let l := factor c d p
  let r := u^(2*g)
  let L := length l u r
  have hl : 512+64*c+128*d*2^(p+1) = l := rfl
  have hp : 512 ≤ l := by omega
  have hr : 0 < r := by unfold r; positivity
  have hL : 0 < L := by unfold L length; positivity
  have ha : 512*(u*r) ≤ L := by
    have hh := Nat.mul_le_mul_right (u*r) hp
    have he := Nat.mul_le_mul_left (l*u*r) (by omega : 1 ≤ l)
    unfold L length
    nlinarith only [hh,he]
  refine ⟨hL,by unfold price; omega,?_,?_,?_,?_,?_⟩
  · have hh : 64*c ≤ L := by
      have hh := Nat.le_mul_of_pos_right l (show 0 < l*u*r by positivity)
      unfold L length
      nlinarith only [hh,show 64*c ≤ l by omega]
    have hh' : 512*r ≤ L := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left r hu)).trans ha
    change 4*(2*r+c*L) ≤ L^2
    nlinarith only [hh',Nat.mul_le_mul_right L hh,show L ≤ L^2 from Nat.le_self_pow (by decide) _]
  · change 16*(l*u)*r*c ≤ l*(l*u)*r
    nlinarith only [Nat.mul_le_mul_right (l*u*r) (by omega : 16*c ≤ l)]
  · have hh := allowance hg (by omega : 1 ≤ l) u p
    change l*r*(L^2)^p ≤ _ at hh
    have he := Nat.mul_le_mul_right (r*(L^2)^p) (by nlinarith only [hl,Nat.zero_le (d*2^(p+1)),Nat.zero_le c] : 16*d*2^(p+1) ≤ l)
    have h : 16*r*d*2^(p+1)*(L^2)^p ≤ (l*u)^(2*g+(4*g+2)*p) :=
      le_trans (by linarith only [he]) hh
    unfold price
    rw [show 2*g+(4*g+2)*p+1+1=2*g+(4*g+2)*p+2 by omega,pow_add (factor c d p*u)]
    change 16*r*(l*u)^2*d*2^(p+1)*(L^2)^p ≤ (l*u)^(2*g+(4*g+2)*p)*(l*u)^2
    nlinarith only [Nat.mul_le_mul_right ((l*u)^2) h]
  · refine le_trans ?_ (Nat.pow_le_pow_left (Nat.le_add_left (100*u^2) 1) g)
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  · change 100*(100*u^2)*r^2 ≤ L^2
    nlinarith only [Nat.pow_le_pow_left ha 2,Nat.zero_le (u^2*r^2)]

end Erdos749.Trap.Partner
