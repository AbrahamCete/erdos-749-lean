import Erdos749.CubicProb

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! Newton identities for the independent, disjoint strict-pair hits. -/

variable (a : Coin) {n i : ℕ}

def powers (a : Coin) (j n : ℕ) := ∑ i ∈ slots n, (a.prob n i)^j
def moment (a : Coin) (j n : ℕ) := a.fac (range (n+1)) j n
def removed (a : Coin) (j n i : ℕ) :=
  a.E (range (n+1)) fun F => fall j ((hits n F).erase i).card

lemma erase_term (j : ℕ) (hi : i ∈ slots n) (F : Finset ℕ) :
    fall (j+1) ((hits n F).erase i).card =
      fall (j+1) (count n F) - ((j:ℝ)+1) *
        (if i ∈ F ∧ n-i ∈ F then fall j ((hits n F).erase i).card else 0) := by
  by_cases h : i ∈ F ∧ n-i ∈ F
  · have hh : i ∈ hits n F := mem_filter.mpr ⟨hi,h⟩
    rw [ite_eq_left h,count,← card_erase_add_one hh]
    linarith only [fall_sub j ((hits n F).erase i).card]
  · have hh : i ∉ hits n F := fun he => h (mem_filter.mp he).2
    rw [ite_eq_right h,mul_zero,sub_zero,erase_eq_of_notMem hh]
    rfl

lemma removed_zero (n i) : removed a 0 n i = 1 := by
  simp only [removed,fall,Nat.descFactorial_zero,Nat.cast_one,Coin.const]

lemma next_removed (j : ℕ) (hi : i ∈ slots n) :
    removed a (j+1) n i = moment a (j+1) n - ((j:ℝ)+1) * (a.prob n i * removed a j n i) := by
  have hh := mem_range.mp hi
  have he := a.pair (S := range (n+1)) (x := i) (y := n-i)
    (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega)
    (fun F => fall j ((hits n F).erase i).card)
    (fun F => by rw [(disjoint_slots hi F).1]) (fun F => by rw [(disjoint_slots hi F).2])
  unfold moment Coin.fac removed Coin.prob
  rw [← he,← Coin.scale]
  conv_lhs => arg 3; ext F; rw [erase_term j hi]
  simp only [Coin.E,mul_sub,sum_sub_distrib]

lemma moment_zero (n) : moment a 0 n = 1 := by
  simp only [moment,Coin.fac,fall,Nat.descFactorial_zero,Nat.cast_one,Coin.const]

lemma moment_step (j n) :
    moment a (j+1) n = ∑ i ∈ slots n, a.prob n i * removed a j n i := by
  rw [moment,Coin.fac_step a (subset_refl _),Coin.sum]
  exact sum_congr rfl fun _ _ => Coin.scale _ _ _ _

lemma moment_one (n) : moment a 1 n = a.total n := by
  simp [moment_step,Coin.total,removed_zero]

lemma moment_two (n) : moment a 2 n = (a.total n)^2 - powers a 2 n := by
  rw [moment_step a 1 n,powers]
  rw [sq]
  conv_rhs => lhs; lhs; rw [Coin.total]
  rw [Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [next_removed a 0 hi,removed_zero,moment_one]
  push_cast
  ring

lemma moment_three (n) :
    moment a 3 n = (a.total n)^3 - 3*a.total n*powers a 2 n + 2*powers a 3 n := by
  have he : moment a 3 n = a.total n*moment a 2 n - 2*a.total n*powers a 2 n +
      2*powers a 3 n := by
    rw [moment_step a 2 n,powers,powers]
    conv_rhs => lhs; lhs; lhs; rw [Coin.total]
    rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [next_removed a 1 hi,next_removed a 0 hi,removed_zero,moment_one]
    push_cast
    ring
  rw [he,moment_two]
  ring

end Erdos749.Moment.Cubic
