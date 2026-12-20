import Erdos749.PulseLog

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

/-! A circular queue of clocks. Burst size s+1 multiplies the old
load by s+2 on return to the queue. Duet uses s=2; Trio uses s=0. -/

structure Cycle (s : ℕ) extends Pulse.Dial where
  B : ℕ
  d : ℕ
  stair : ∀ i, i+1 < m → w i ≤ w (i+1)
  wrap : w (m-1) ≤ (s+2)*w 0
  pace : ∀ i < m, (s+1)*B*w i ≤ d*(toDial.total + (s+1)*toDial.init i)

namespace Cycle
variable {s : ℕ} (a : Cycle s) {t u v i j : ℕ}

def slot (j : ℕ) : Fin a.m := ⟨j % a.m, Nat.mod_lt _ a.pos⟩
def heft (j : ℕ) := a.w (j%a.m) * (s+2)^(j/a.m)
def startAt (j : ℕ) := (a.total + (s+1)*a.init (j%a.m))*(s+2)^(j/a.m)

lemma next (j : ℕ) :
    ((j+1)%a.m = j%a.m+1 ∧ (j+1)/a.m = j/a.m) ∨
    (j%a.m = a.m-1 ∧ (j+1)%a.m = 0 ∧ (j+1)/a.m = j/a.m+1) := by
  have hp := a.pos
  have hl := Nat.mod_lt j hp
  have e := (Nat.mod_add_div j a.m).symm
  by_cases h : j%a.m+1 < a.m
  · left
    have hh : j+1 = j%a.m+1 + a.m*(j/a.m) := by omega
    rw [hh,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,
      Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,zero_add]
    exact ⟨rfl,rfl⟩
  · right
    have hh : j+1 = a.m*(j/a.m+1) := by rw [mul_add,mul_one]; omega
    rw [hh,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hp]
    exact ⟨by omega,rfl,rfl⟩

lemma advance (j : ℕ) : a.startAt (j+1) = a.startAt j + (s+1)*a.heft j := by
  have hp := a.pos
  unfold startAt heft
  rcases a.next j with h|h
  · rw [h.1,h.2,Pulse.Dial.step]; ring
  · have hh : a.total = a.init (j%a.m)+a.w (j%a.m) := by
      conv_lhs => rw [Pulse.Dial.total,show a.m = j%a.m+1 by omega,Pulse.Dial.step]
    rw [h.2.1,h.2.2,pow_succ,hh]
    have h₀ : a.init 0 = 0 := by simp [Pulse.Dial.init]
    rw [h₀]; ring

lemma growing : Monotone a.heft := monotone_nat_of_le_succ fun j => by
  unfold heft
  rcases a.next j with h|h
  · have hi := Nat.mod_lt (j+1) a.pos
    rw [h.1,h.2]
    exact Nat.mul_le_mul_right _ (a.stair _ (by omega))
  · rw [h.1,h.2.1,h.2.2,pow_succ']
    exact (Nat.mul_le_mul_right _ a.wrap).trans (le_of_eq (by ring))

lemma paced (j : ℕ) : (s+1)*a.B*a.heft j ≤ a.d*a.startAt j := by
  rw [heft,startAt,← mul_assoc,← mul_assoc a.d]
  exact Nat.mul_le_mul_right _ (a.pace _ (Nat.mod_lt j a.pos))

lemma liveAt (j : ℕ) : 0 < a.heft j := Nat.mul_pos
  (a.live _ (Nat.mod_lt j a.pos)) (by positivity)

lemma rise : StrictMono a.startAt := strictMono_nat_of_lt_succ fun j => by
  rw [advance]
  have := a.liveAt j
  have : 0 < (s+1)*a.heft j := by positivity
  omega

lemma begins : a.startAt 0 = a.total := by simp [startAt,Pulse.Dial.init]

lemma exists_gt (t : ℕ) : ∃ n, t < a.startAt (n+1) := ⟨t,a.rise.id_le _⟩

def burst (t : ℕ) := Nat.find (a.exists_gt t)
def spent (t : ℕ) := t - a.startAt (a.burst t)

lemma right (t : ℕ) : t < a.startAt (a.burst t+1) := Nat.find_spec (a.exists_gt t)
lemma left (ht : a.total ≤ t) : a.startAt (a.burst t) ≤ t := by
  rcases Nat.eq_zero_or_pos (a.burst t) with h|h
  · rwa [h,a.begins]
  · have hi : a.burst t-1 < a.burst t := by omega
    have hh := Nat.find_min (a.exists_gt t) hi
    rw [Nat.sub_add_cancel h] at hh
    exact le_of_not_gt hh

lemma position (ht : a.total ≤ t) : a.startAt (a.burst t) + a.spent t = t :=
  Nat.add_sub_of_le (a.left ht)

lemma before (h : u ≤ v) : a.burst u ≤ a.burst v :=
  Nat.find_min' (a.exists_gt u) (h.trans_lt (a.right v))

lemma budget (ht : a.total ≤ t) : a.spent t ≤ (s+1)*a.heft (a.burst t) := by
  have h := a.right t
  rw [a.advance] at h
  have := a.position ht
  omega

lemma pinned (h : a.startAt j ≤ t) (h' : t < a.startAt (j+1)) :
    a.burst t = j := by
  apply le_antisymm (Nat.find_min' (a.exists_gt t) h')
  by_contra! h₁
  exact (a.right t).not_ge ((a.rise.monotone h₁).trans h)

end Cycle

end Erdos749.Duet
