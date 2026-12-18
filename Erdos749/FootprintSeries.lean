import Erdos749.FootprintUpper

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

open Erdos749.Width
variable {A : Set ℕ} {C : ℝ} {m i j n : ℕ}

/-!
A necessary summability condition over *all* moduli. Replacing the
footprint by its lower envelope is important: even a very sparse
sequence of square-root-sized projections is excluded.
-/

def inverseSquare (A : Set ℕ) (n : ℕ) : ℝ := 1/(envelope A n:ℝ)^2

lemma inverse_mono (ha : A.Nonempty) : Antitone (inverseSquare A) := by
  intro i j h
  have hp := envelope_pos ha i
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (envelope_mono A h)) 2)

lemma expand_band (ha : A.Nonempty) (m : ℕ) :
    ∑ i ∈ range (4^m), inverseSquare A i ≤
      inverseSquare A 0 + 3*∑ i ∈ range m, toll A i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (4:ℕ)^(m+1) = 4^m + 3*4^m by ring,sum_range_add,sum_range_succ (toll A)]
    have he : ∑ i ∈ range (3*4^m), inverseSquare A (4^m+i) ≤ 3*toll A m := by
      refine (sum_le_sum (g := fun _ => inverseSquare A (4^m))
        (fun i _ => inverse_mono ha (Nat.le_add_right _ _))).trans_eq ?_
      rw [sum_const,card_range,nsmul_eq_mul,inverseSquare,toll]
      push_cast
      ring
    linarith

theorem envelope_summable (hc : GlobalCap A C) (hd : 0 < (A+A).upperDensity) :
    Summable (inverseSquare A) := by
  have ha := nonempty_of_upper hd
  refine summable_of_sum_range_le (c := inverseSquare A 0 + 3*(48*C/(A+A).upperDensity))
    (fun n => by unfold inverseSquare; positivity) ?_
  intro n
  let m := Nat.log 4 n + 1
  have hh : n ≤ 4^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).le
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hh)
    (fun _ _ _ => by unfold inverseSquare; positivity)).trans
      ((expand_band ha m).trans (by linarith only [toll_budget hc hd m]))

theorem residue_summable (hc : GlobalCap A C) (hd : 0 < (A+A).upperDensity) :
    Summable (fun q : ℕ => 1/((classes A q).card:ℝ)^2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (envelope_summable hc hd)
  intro q
  by_cases hp : 0 < q
  · have hh := envelope_pos (nonempty_of_upper hd) q
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (envelope_le A le_rfl hp)) 2)
  · rw [Nat.eq_zero_of_le_zero (le_of_not_gt hp)]
    simp [classes,inverseSquare]

end Erdos749.Projection
