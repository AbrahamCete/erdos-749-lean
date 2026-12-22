import Erdos749.CedarGrowth

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

open Real

variable {c : Config} {S T : Shell c} {l u v : Leaf} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Balancing window depth with leaf count. Only the logarithm of
the cap enters; none of the field-size costs enter that logarithm. -/

variable {P : Plan c}

structure Balance (P : Plan c) (R : ℕ) : Prop where
  many : c.D+3 ≤ 2*P.h
  base : 4 ≤ P.h
  thick : 5 ≤ P.Q
  depth : P.h = R*P.Q
  scale : P.Q ≤ P.h
  price : P.B ≤ 2*P.Q
  arity : R*P.L ≤ P.Q

namespace Balance

variable (bal : Balance P R)
include bal

lemma skeleton : c.leaves ≤ 20*P.h := by
  unfold Config.leaves
  have := bal.many;omega

lemma room : P.rooms ≤ 3*R := by
  have hr : 0 < R := Nat.pos_of_mul_pos_right (bal.depth ▸
    (show 0 < P.h by have := bal.base;omega) : 0 < R*P.Q)
  have he : c.D+3 ≤ 2*R*P.Q := by rw [mul_assoc,← bal.depth]; exact bal.many
  have hh := Nat.div_le_div_right (c:=P.Q) he
  rw [Nat.mul_div_cancel _ P.qp] at hh
  unfold Plan.rooms; omega

lemma live : P.live ≤ 7*P.L*P.h := by
  by_cases hp : 0 < P.L
  · have := bal.scale
    have := bal.base
    have := bal.price
    have hh := Nat.le_mul_of_pos_left P.h hp
    unfold Plan.live
    apply (Code.space_le ..).trans
    unfold Code.allowance
    apply (min_le_left _ _).trans
    rw [mul_assoc 2,mul_assoc 7]
    omega
  · have he := P.code.spell _ le_rfl
    rw [P.code.full] at he
    have hi := he.good _ (List.mem_singleton_self _)
    have hh : ∃ k, P.h = k+1 := ⟨P.h-1,by have := bal.base;omega⟩
    obtain ⟨k,hk⟩ := hh
    rw [hk,Rod.binary,Rod.bounded] at hi
    omega

lemma leaves : P.leaves ≤ 61*P.h*P.Q := by
  unfold Plan.leaves
  apply (Nat.add_le_add (Nat.mul_le_mul bal.skeleton bal.price)
    (Nat.mul_le_mul bal.room bal.live)).trans
  calc
    _ = 40*P.h*P.Q + 21*P.h*(R*P.L) := by ring
    _ ≤ 40*P.h*P.Q + 21*P.h*P.Q :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ bal.arity) _
    _ = _ := by ring

lemma blocks : c.leaves*P.L ≤ 20*P.h*P.Q := by
  have hr : 0 < R := Nat.pos_of_mul_pos_right (bal.depth ▸
    (show 0 < P.h by have := bal.base;omega) : 0 < R*P.Q)
  exact Nat.mul_le_mul bal.skeleton ((Nat.le_mul_of_pos_left _ hr).trans bal.arity)

lemma trials : P.trials ≤ 2^(8+8*P.h*P.Q) := by
  rw [Plan.trials,Plan.stride,P.pow,← pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 160 ≤ 2^8 by decide))).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left P.h bal.thick
  nlinarith

theorem cap : P.cap ≤ 2^(128*P.h*P.Q) := by
  rw [Plan.cap,Plan.prefixCap]
  refine (Nat.mul_le_mul_left _ bal.trials).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := bal.leaves
  have h2 := (Nat.le_mul_of_pos_left P.L (by unfold Config.leaves; omega : 0 < c.leaves)).trans bal.blocks
  have h3 := Nat.mul_le_mul bal.base bal.thick
  rw [mul_assoc 61] at h1
  rw [mul_assoc 20] at h2
  rw [mul_assoc 8,mul_assoc 128]
  omega

end Balance

end Erdos749.Cedar
