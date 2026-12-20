import Erdos749.CoupledScale

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! The auxiliary digit is shifted *without* wraparound. For a fixed
primary pair all shifts cancel in both low and high equations. -/

variable (P : Plan) {k l N p a b : ℕ}

instance aux_digits : NeZero P.u.D := ⟨P.u.D_pos.ne'⟩
abbrev Assignment := Address → Fin P.u.D
abbrev Schedule (N : ℕ) := ↥(P.s.slots N) → Fin P.u.D
abbrev Options (N : ℕ) := P.s.Draw N × P.Schedule N
def fill (d : P.Schedule N) : P.Assignment :=
  fun x => if h : x ∈ P.s.slots N then d ⟨x,h⟩ else 0

def point (d : P.Assignment) (k p a : ℕ) : P.s.Point k :=
  (p,fun i => ⟨(d (k,p,i)).val + P.u.x i a,by
    rw [P.tags]
    have := (d (k,p,i)).isLt
    have := P.u.x_lt i a
    omega⟩)
def plain (k a : ℕ) := P.point 0 k 0 a

lemma point_mem {d : P.Assignment} (hp : p ∈ P.s.shell k) (a : ℕ) :
    P.point d k p a ∈ P.s.pool k := P.s.mem_pool.mpr hp

lemma bit_point (d k p a i) (hi : i < k) :
    P.s.bit (P.point d k p a) i = (d (k,p,i)).val + P.u.x i a := by
  simp [Scheme.bit,hi,point]

lemma z_point (d k p a i) (hi : i < k) :
    P.s.z (P.point d k p a) i = P.s.x i p + 2*P.s.D*((d (k,p,i)).val + P.u.x i a) := by
  rw [Scheme.z,P.bit_point _ _ _ _ _ hi]
  rfl

lemma point_inj {d : P.Assignment} (ha : a ∈ P.u.shell k) (hb : b ∈ P.u.shell k)
    (he : P.point d k p a = P.point d k p b) : a = b := by
  apply P.u.shell_inj ha hb
  intro i hi
  have hh := congrArg (fun z => P.s.bit z i) he
  rw [P.bit_point _ _ _ _ _ hi,P.bit_point _ _ _ _ _ hi] at hh
  exact Nat.add_left_cancel hh

def pair (d : P.Assignment) (k l p q : ℕ) (u : ℕ × ℕ) : P.s.Link k l :=
  (P.point d k p u.1,P.point d l q u.2)

lemma low_aux {d : P.Assignment} {q : ℕ} {u v : ℕ × ℕ} (hl : l ≤ k)
    (he : P.s.Low (P.pair d k l p q u) (P.pair d k l p q v)) :
    P.u.aligned l u.1 u.2 v.1 v.2 := by
  intro i hi
  have hh := (P.s.low_split he i hi).2
  simp only [pair,P.bit_point _ _ _ _ _ hi,P.bit_point _ _ _ _ _ (hi.trans_le hl)] at hh
  omega

lemma z_cancel (d k p a b i) (hi : i < k) :
    (P.s.z (P.point d k p b) i : P.s.K) - P.s.z (P.point d k p a) i =
      (P.s.z (P.plain k b) i : P.s.K) - P.s.z (P.plain k a) i := by
  unfold plain
  rw [P.z_point _ _ _ _ _ hi,P.z_point _ _ _ _ _ hi,P.z_point _ _ _ _ _ hi,P.z_point _ _ _ _ _ hi]
  push_cast
  ring

lemma high_cancel {d : P.Assignment} {w : P.s.Table} {i : ℕ} (hi : i < k)
    (he : P.s.Y w i (P.point d k p a) = P.s.Y w i (P.point d k p b)) :
    P.s.Y w i (P.plain k a) = P.s.Y w i (P.plain k b) := by
  have hv := P.s.gap (u := (P.point d k p a,P.plain 0 0)) (v := (P.point d k p b,P.plain 0 0)) w i
  have hw := P.s.gap (u := (P.plain k a,P.plain 0 0)) (v := (P.plain k b,P.plain 0 0)) w i
  dsimp only at hv hw
  rw [he,sub_self,P.z_cancel _ _ _ _ _ _ hi] at hv
  apply Eq.symm
  rw [← sub_eq_zero,hw,hv]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [P.z_cancel _ _ _ _ _ _ ((mem_range.mp hj).trans hi)]

end Erdos749.Coupled.Plan
