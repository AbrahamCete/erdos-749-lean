import Erdos749.CoralWave

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Orchard

lemma generator (hm : 0 < m) :
    ∃ a : F, a ≠ 0 ∧ a ∈ cell 3 m ∧ a ^ (3^m - 1) = 1 ∧
      ∀ i j : ℕ, i < 3^m - 1 → j < 3^m - 1 → a^i = a^j → i = j := by
  obtain ⟨hf,hc⟩ := cell_size 3 hm
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (cell 3 m)ˣ)
  rw [Nat.card_units,hc] at hx
  refine ⟨x.val.val, fun h => x.ne_zero (Subtype.ext h), x.val.property, ?_, ?_⟩
  · have he := congrArg (fun z : (cell 3 m)ˣ => z.val.val) (pow_orderOf_eq_one x)
    rw [hx] at he
    simpa using he
  · intro i j hi hj he
    rw [← hx] at hi hj
    apply pow_injOn_Iio_orderOf (x := x) hi hj
    exact Units.ext (Subtype.ext (by simpa
      using he))

namespace Pace

variable (q : Pace)

/-- Any cyclic subgroup here has a representative in the common algebraic closure. -/
def root (hd : 0 < d) (i : ℕ) :=
  (generator (Nat.mul_pos (q.pos i) hd)).choose

lemma root_mem (hd : 0 < d) (i : ℕ) :
    q.root hd i ∈ cell 3 (q.step i * d) :=
  (generator (Nat.mul_pos (q.pos i) hd)).choose_spec.2.1

lemma root_inj (hd : 0 < d) (i : ℕ)
    (hj : j < 3^(q.step i*d)-1) (hk : k < 3^(q.step i*d)-1)
    (he : q.root hd i ^ j = q.root hd i ^ k) : j = k :=
  (generator (Nat.mul_pos (q.pos i) hd)).choose_spec.2.2.2 _ _ hj hk he

def gen (hd : 0 < d) : S := lift (q.root hd)

lemma gen_mem (hd : 0 < d) : q.gen hd ∈ q.field d :=
  q.fixed.mpr (Eventually.of_forall (q.root_mem hd))

lemma rank (hd : 0 < d) : Function.Injective
    (fun j : Fin d => q.turn j.val (q.gen hd)) := by
  intro j k he
  unfold gen at he
  simp only [turn_lift] at he
  obtain ⟨i,hi,hu⟩ :=
    ((lift_eq.mp he).and ((eventually_gt_atTop 0).filter_mono late)).exists
  have h (u : Fin d) : 3^(q.step i*u.val) < 3^(q.step i*d)-1 := by
    have hh : q.step i*u.val+2 ≤ q.step i*d := by
      have := Nat.mul_le_mul_left (q.step i) u.isLt
      rw [Nat.mul_succ] at this
      have := q.high i
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hh
    rw [pow_add] at this
    have : 0 < 3^(q.step i*u.val) := by positivity
    omega
  rw [orbit,orbit,iterateFrobenius_def,iterateFrobenius_def] at hi
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (q.pos i)
    (Nat.pow_right_injective (by decide : 2 ≤ 3) (q.root_inj hd i (h j) (h k) hi)))

abbrev seed : S := q.gen (show 0 < 1 by decide)

lemma seed_inj : Function.Injective (fun i : ℕ => q.seed^i) := by
  intro j k he
  simp only [seed, gen] at he
  rw [← map_pow, ← map_pow] at he
  obtain ⟨i,hi,hu⟩ := ((lift_eq.mp he).and
    ((eventually_gt_atTop (j+k)).filter_mono late)).exists
  have hh : i ≤ 3^(q.step i*1)-1 := by
    rw [Nat.mul_one]; have := (q.high i).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)); omega
  exact q.root_inj (by decide : 0 < 1) i (by omega) (by omega) hi

end Pace

end Erdos749.Coral
