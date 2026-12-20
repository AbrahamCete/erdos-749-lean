import Erdos749.CascadeUniform

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

/-! A clock is advanced in one uninterrupted block per epoch.
All m clocks start the epoch with load z and finish with load 4z+1.
Only two partially filled blocks must be allowed for on any interval. -/

def epoch : ℕ → ℕ
  | 0 => 0
  | n+1 => 4 * epoch n + 1

lemma rising : StrictMono epoch := strictMono_nat_of_lt_succ fun i => by
  rw [epoch]
  omega

variable {m : ℕ}
structure Wheel where
  m : ℕ
  pos : 0 < m

namespace Wheel
variable (a : Wheel) {u v t : ℕ}

lemma exists_gt (t : ℕ) : ∃ n, t < a.m * epoch (n+1) :=
  ⟨t, lt_of_lt_of_le (Nat.lt_succ_self _)
    ((rising.id_le _).trans (Nat.le_mul_of_pos_left _ a.pos))⟩

def idx (t : ℕ) := Nat.find (a.exists_gt t)
def z (t : ℕ) := epoch (a.idx t)
def span (t : ℕ) := 3 * a.z t + 1
def offset (t : ℕ) := t - a.m * a.z t
def part (t j : ℕ) := min (a.span t) (a.offset t - j * a.span t)
def load (t : ℕ) (i : Fin a.m) := a.z t + a.part t i

lemma left (t : ℕ) : a.m * a.z t ≤ t := by
  unfold z
  cases h : a.idx t with
  | zero => simp [epoch]
  | succ n =>
    apply le_of_not_gt
    exact Nat.find_min (a.exists_gt t) (show n < a.idx t by omega)

lemma right (t : ℕ) : t < a.m * (4 * a.z t + 1) := by
  change t < a.m * (4 * epoch (Nat.find (a.exists_gt t)) + 1)
  rw [← epoch]
  exact Nat.find_spec (a.exists_gt t)

lemma off (t : ℕ) : a.offset t < a.m * a.span t := by
  have hl := a.left t
  have h := a.right t
  unfold offset span
  have : a.m * (4 * a.z t + 1) = a.m * a.z t + a.m * (3 * a.z t + 1) := by ring
  omega

lemma earlier (h : u ≤ v) : a.idx u ≤ a.idx v :=
  Nat.find_min' (a.exists_gt u) (h.trans_lt (Nat.find_spec (a.exists_gt v)))

lemma same (h : a.idx u = a.idx v) : a.z u = a.z v := congrArg epoch h

lemma jump (h : a.idx u < a.idx v) : 4 * a.z u + 1 ≤ a.z v := by
  unfold z
  rw [← epoch]
  exact rising.monotone h

lemma low (t : ℕ) (i : Fin a.m) : a.z t ≤ a.load t i := Nat.le_add_right _ _

lemma high (t : ℕ) (i : Fin a.m) : a.load t i ≤ 4 * a.z t + 1 := by
  unfold load part span
  omega

lemma mono (h : u ≤ v) (i : Fin a.m) : a.load u i ≤ a.load v i := by
  rcases (a.earlier h).eq_or_lt with he|hl
  · simp only [load,part,span,offset,a.same he]
    omega
  · exact (a.high u i).trans ((a.jump hl).trans (a.low v i))

lemma total_part (t n : ℕ) : ∑ i ∈ range n, a.part t i =
    min (n * a.span t) (a.offset t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.succ_mul,part]
    omega

lemma total (t : ℕ) : ∑ i, a.load t i = t := by
  unfold load
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (a.part t), a.total_part, min_eq_right (a.off t).le]
  unfold offset
  exact Nat.add_sub_of_le (a.left t)

def Partial (t : ℕ) (i : Fin a.m) : Prop :=
  a.z t < a.load t i ∧ a.load t i < 4 * a.z t + 1

lemma at_most_one (t : ℕ) :
    (univ.filter (a.Partial t)).card ≤ 1 := by
  apply card_le_one.mpr
  have aux : ∀ i j : Fin a.m, a.Partial t i → a.Partial t j → i.val ≤ j.val := by
    intro i j hi hj
    by_contra! h
    have := Nat.mul_le_mul_right (a.span t) h
    rw [Nat.succ_mul] at this
    unfold Partial load part at hi hj
    unfold span at *
    omega
  intro i hi j hj
  rw [mem_filter] at hi hj
  exact Fin.ext (le_antisymm (aux i j hi.2 hj.2) (aux j i hj.2 hi.2))

lemma changed {i : Fin a.m} (h : u ≤ v) (h' : a.load u i < a.load v i)
    (hu : ¬a.Partial u i) (hv : ¬a.Partial v i) :
    4 * a.load u i + 1 ≤ a.load v i := by
  have := a.low u i
  have := a.high u i
  have := a.low v i
  have := a.high v i
  unfold Partial at hu hv
  rcases (a.earlier h).eq_or_lt with he|hl
  · have := a.same he; omega
  · have := a.jump hl
    have : a.z v = 4 * a.z u + 1 ∨ 4*(4*a.z u+1)+1 ≤ a.z v := by
      by_cases h1 : a.idx u + 1 = a.idx v
      · left; unfold z; rw [← h1,epoch]
      · right
        have h2 : a.idx u + 2 ≤ a.idx v := by omega
        have h3 := rising.monotone h2
        rw [epoch,epoch] at h3
        exact h3
    omega

end Wheel

end Erdos749.Relay
