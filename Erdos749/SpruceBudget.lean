import Erdos749.SpruceFallback

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Spruce
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Each live tape footprint is proportional to the compressed
display size times the logarithm of the bit length. The arity is
paid only once, not once per level and not once per scratch slot. -/

variable {c : Canopy.Config} {P : Plan c}

lemma space (hr : 2 ≤ r) (hj : j+16 ≤ r) :
    Code.space (r^(j+16)) (r^(j+16)) (r^24) ≤ 24*r^26 := by
  have hp : 0 < r := by omega
  have he : Nat.log 2 (r^(j+16)) ≤ r^2 := by
    have hh := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=r)).le (j+16)
    rw [←pow_mul] at hh
    have hh' : r*(j+16) ≤ r^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hj
    have hx := hh.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh')
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity)
      (hx.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
  have hw : 2 ≤ r^2 := hr.trans (Nat.le_self_pow (by decide) _)
  have := Nat.one_le_pow 24 r hp
  apply (Code.space_le ..).trans
  unfold Code.allowance
  refine (min_le_right _ _).trans ?_
  exact (Nat.mul_le_mul (by omega : Nat.log 2 (r^(j+16))+2 ≤ 2*r^2)
    (by omega : 8*r^24+4 ≤ 12*r^24)).trans_eq (by ring)

lemma ceiling (hm : 5 ≤ m) (hh : c.D = m+1) (hq : P.Q = 1) (hn : 0 < r)
    (hb : P.B = r^24) (hv : P.live ≤ 24*r^26) :
    P.leaves ≤ 68*(m*r^26) := by
  have hl : c.leaves ≤ 20*m := by unfold Canopy.Config.leaves; omega
  have hu : P.rooms ≤ 2*m := by rw [Plan.rooms,hq,Nat.div_one]; omega
  have hs : P.B ≤ r^26 := hb.le.trans (Nat.pow_le_pow_right hn (by decide))
  exact (Nat.add_le_add (Nat.mul_le_mul hl hs) (Nat.mul_le_mul hu hv)).trans_eq (by ring)

lemma trials (hq : P.Q = 1) : P.trials ≤ 2^(8+32*P.h) := by
  rw [Plan.trials,Plan.stride,hq,P.pow,←pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 160 ≤ 2^8 by decide))).trans ?_
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma cap (hp : 1 ≤ P.h) (hl : P.L ≤ P.h) (hq : P.Q = 1) (hw : P.leaves ≤ 68*P.h) :
    P.cap ≤ 2^(128*P.h) := by
  rw [Plan.cap,Plan.prefixCap]
  refine (Nat.mul_le_mul_left _ (trials hq)).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Erdos749.Spruce
