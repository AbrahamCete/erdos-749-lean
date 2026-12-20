import Erdos749.CoupledRates

open Finset Real Filter AdditiveCombinatorics Erdos749.Tagged
open scoped Classical
noncomputable section
namespace Erdos749.Coupled

variable {g m : ℕ}

lemma head_good (hg : 2 ≤ g) (hm : 100 ≤ m) :
    ∃ P : Plan, P.s.g = g ∧ P.E = (major g+minor g)*m ∧
      P.s.h = headBits g*m ∧ P.s.t = tailBits g*m := by
  let h := headBits g*m
  let t := tailBits g*m
  let e := major g*m
  let r := minor g*m
  have hm' : 0 < m := by omega
  have he : 4 ≤ e := by
    have hh : 1 ≤ major g := by unfold major z x; exact Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_right m hh
    unfold e
    omega
  have hr : 4 ≤ r := by
    have hh : 1 ≤ minor g := by unfold minor y x; exact Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_right m hh
    unfold r
    omega
  have ha : 2*e < h := by
    unfold e h
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (head_room g) hm'
  have hb : 2*r+1 < t := by
    have ht := Nat.mul_lt_mul_of_pos_right (tail_room g) hm'
    rw [add_mul,one_mul,mul_assoc] at ht
    unfold t r
    omega
  have hx : e*(2*h+t) ≤ h^2 := by
    unfold e h t
    linarith only [congrArg (· * m^2) (head_balance g)]
  have hy : (e+r)*e + 20*h + g*h*(r+1) ≤ g*h*t := full_price hg hm
  have hs : e^2+8*h ≤ g*h*t := by
    linarith only [hy,Nat.zero_le (r*e),Nat.zero_le h,Nat.zero_le (g*h*(r+1))]
  let s : Scheme := ⟨g,h,t,e,hg,ha,by omega,he,hx,hs⟩
  let b := t-1
  have hz : b+1 = t := by unfold b; omega
  have ht : 2*r < b := by omega
  have h₁ : r*(2*b+1) ≤ b^2 := by
    have := Nat.mul_le_mul_right b ht
    rw [Nat.succ_mul] at this
    nlinarith
  have h₂ : r^2+8*b ≤ (r^2+8*b+2)*b*1 := by
    rw [mul_one]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
  let u : Scheme := ⟨r^2+8*b+2,b,1,r,by omega,ht,by norm_num,hr,h₁,h₂⟩
  have h₃ : r^2 + 20*b ≤ (h+t)*(b-2*r) := by
    have hi : r^2 + 20*t + (h+t)*(2*r+1) ≤ (h+t)*t := tail_price hg hm
    rw [Nat.mul_sub (h+t) b (2*r)]
    have hj : (h+t)*t = (h+t)*b + (h+t) := by rw [← hz]; ring
    rw [mul_add (h+t) (2*r),mul_one] at hi
    omega
  have h₄ : (e+r)*e + 20*h ≤ g*h*(b-r) := by
    rw [Nat.mul_sub (g*h) b r]
    have hi : g*h*t = g*h*b + g*h := by rw [← hz]; ring
    rw [mul_add (g*h) r,mul_one] at hy
    omega
  refine ⟨⟨s,u,hz,h₃,h₄⟩,rfl,?_,rfl,rfl⟩
  dsimp only [Plan.E,s,u,e,r]
  ring

end Erdos749.Coupled
