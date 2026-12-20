import Erdos749.RelayCount

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! The first pass loads the clocks. Thereafter each uninterrupted
burst doubles the clock on which it is spent. The initial weights
may be staggered to keep the current burst short at every time. -/

def epoch : ℕ → ℕ
  | 0 => 0
  | i+1 => 2^i

def span (z : ℕ) := max 1 z

lemma next (i) : epoch (i+1) = epoch i + span (epoch i) := by
  cases i with
  | zero => decide
  | succ i =>
    simp only [epoch,span,pow_succ,max_eq_right (Nat.one_le_pow i 2 (by decide))]
    omega

lemma rises : StrictMono epoch := strictMono_nat_of_lt_succ fun i => by
  rw [next]; unfold span; omega

structure Dial where
  m : ℕ
  pos : 0 < m
  w : ℕ → ℕ
  live : ∀ i, i < m → 0 < w i

namespace Dial
variable (a : Dial) {t u v : ℕ}

def init (j : ℕ) := ∑ i ∈ range j, a.w i
def total := a.init a.m
lemma step (j) : a.init (j+1) = a.init j + a.w j := sum_range_succ _ _
lemma before : Monotone a.init := monotone_nat_of_le_succ fun j => by rw [step]; omega
lemma pos_total : 0 < a.total :=
  (show 0 < a.init 1 by rw [step]; exact Nat.add_pos_right _ (a.live 0 a.pos)).trans_le
    (a.before a.pos)

lemma exists_gt (t : ℕ) : ∃ n, t < a.total * epoch (n+1) :=
  ⟨t,lt_of_lt_of_le (Nat.lt_succ_self _)
    ((rises.id_le _).trans (Nat.le_mul_of_pos_left _ a.pos_total))⟩

def idx (t : ℕ) := Nat.find (a.exists_gt t)
def z (t : ℕ) := epoch (a.idx t)
def block (t j : ℕ) := a.w j * span (a.z t)
def endAt (t j : ℕ) := a.init j * span (a.z t)
def offset (t : ℕ) := t - a.total * a.z t
def part (t j : ℕ) := min (a.block t j) (a.offset t - a.endAt t j)
def load (t : ℕ) (i : Fin a.m) := a.w i * a.z t + a.part t i

lemma left (t : ℕ) : a.total * a.z t ≤ t := by
  unfold z
  cases h : a.idx t with
  | zero => simp [epoch]
  | succ n =>
    apply le_of_not_gt
    exact Nat.find_min (a.exists_gt t) (show n < a.idx t by omega)

lemma right (t : ℕ) : t < a.total * (a.z t + span (a.z t)) := by
  unfold z; rw [← next]; exact Nat.find_spec (a.exists_gt t)

lemma off (t) : a.offset t < a.endAt t a.m := by
  have hh := a.right t
  have := a.left t
  rw [mul_add] at hh
  unfold offset endAt total at *
  omega

lemma earlier (h : u ≤ v) : a.idx u ≤ a.idx v :=
  Nat.find_min' (a.exists_gt u) (h.trans_lt (Nat.find_spec (a.exists_gt v)))

lemma same (h : a.idx u = a.idx v) : a.z u = a.z v := congrArg epoch h
lemma jump (h : a.idx u < a.idx v) : a.z u + span (a.z u) ≤ a.z v := by
  unfold z; rw [← next]; exact rises.monotone h

lemma low (t : ℕ) (i : Fin a.m) : a.w i * a.z t ≤ a.load t i := Nat.le_add_right _ _

lemma high (t : ℕ) (i : Fin a.m) : a.load t i ≤ a.w i * (a.z t + span (a.z t)) := by
  rw [mul_add]; unfold load part block; omega

lemma mono (h : u ≤ v) (i : Fin a.m) : a.load u i ≤ a.load v i := by
  rcases (a.earlier h).eq_or_lt with he|hl
  · simp only [load,part,block,offset,endAt,a.same he]; omega
  · exact (a.high u i).trans ((Nat.mul_le_mul_left _ (a.jump hl)).trans (a.low v i))

lemma add_block (t j) : a.endAt t (j+1) = a.endAt t j + a.block t j := by
  rw [endAt,step,add_mul]; rfl

lemma total_part (t n) : ∑ i ∈ range n, a.part t i = min (a.endAt t n) (a.offset t) := by
  induction n with
  | zero => simp [endAt,init]
  | succ n ih =>
    rw [sum_range_succ, ih, a.add_block,part]
    omega

lemma sum_load (t : ℕ) : ∑ i, a.load t i = t := by
  unfold load
  rw [sum_add_distrib,← sum_mul,Fin.sum_univ_eq_sum_range a.w,
    Fin.sum_univ_eq_sum_range (a.part t),a.total_part,min_eq_right (a.off t).le]
  exact Nat.add_sub_of_le (a.left t)

def Partial (t : ℕ) (i : Fin a.m) : Prop :=
  a.w i * a.z t < a.load t i ∧ a.load t i < a.w i * (a.z t + span (a.z t))

lemma position {i} (h : a.Partial t i) :
    a.endAt t i < a.offset t ∧ a.offset t < a.endAt t (i.val+1) := by
  rw [add_block]
  unfold Partial load part at h
  rw [mul_add] at h
  unfold block at *
  omega

lemma unique (t) : (univ.filter (a.Partial t)).card ≤ 1 := by
  apply card_le_one.mpr
  have aux : ∀ i j : Fin a.m, a.Partial t i → a.Partial t j → i.val ≤ j.val := by
    intro i j hi hj
    by_contra! h
    have hh : a.endAt t (j.val+1) ≤ a.endAt t i :=
      Nat.mul_le_mul_right _ (a.before h)
    exact (a.position hj).2.not_ge (hh.trans (a.position hi).1.le)
  intro i hi j hj
  rw [mem_filter] at hi hj
  exact Fin.ext (le_antisymm (aux i j hi.2 hj.2) (aux j i hj.2 hi.2))

end Dial

end Erdos749.Pulse
