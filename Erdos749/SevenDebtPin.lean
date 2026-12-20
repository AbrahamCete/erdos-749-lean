import Erdos749.PowerDebtQuarter

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked Erdos749.Moment.PowerDebt
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.SevenDebt

/-! The seventh vertex moment allows one coordinate to be fixed
before using all the marked triple-hit constraints. -/

variable {a : Coin} {n N i j : ℕ} {v : Weights}

structure Seven (a : Coin) (n N : ℕ) (v : Weights) extends Vertices a n N v where
  match7 : ∀ U ⊆ range N, U.card ≤ 7 →
    ∑ F ∈ (range N).powerset, v F * test U F = ∏ i ∈ U, a.p i

def pin (a : Coin) (i : ℕ) : Coin where
  p j := if j = i then 1 else a.p j
  pos j := by split; norm_num; exact a.pos j
  bound j := by split; rfl; exact a.bound j

def restrict (a : Coin) (i : ℕ) (v : Weights) : Weights :=
  fun F => v F * test {i} F / a.p i

lemma Seven.pin (h : Seven a n N v) (hi : i ∈ range N) (hp : 0 < a.p i) :
    Vertices (SevenDebt.pin a i) n N (restrict a i v) := by
  refine ⟨h.length,fun F hF => ?_,fun F hF hc => ?_,?_⟩
  · have := h.pos F hF
    unfold restrict test
    split <;> positivity
  · simp [restrict,h.cap F hF hc]
  intro U hu hk
  have he (F) : restrict a i v F * test U F = v F * test (insert i U) F / a.p i := by
    simp only [restrict,test,singleton_subset_iff,insert_subset_iff]
    by_cases hz : i ∈ F <;> by_cases hy : U ⊆ F <;> simp [hz,hy]
  rw [sum_congr rfl (fun F _ => he F),← Finset.sum_div,
    h.match7 _ (insert_subset hi hu) ((card_insert_le _ _).trans (by omega))]
  have hh : ∏ j ∈ U, (SevenDebt.pin a i).p j = ∏ j ∈ U.erase i, a.p j := by
    by_cases hz : i ∈ U
    · rw [← mul_prod_erase U (SevenDebt.pin a i).p hz,
        show (SevenDebt.pin a i).p i = 1 by simp [SevenDebt.pin],one_mul]
      exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [erase_eq_of_notMem hz]
    exact prod_congr rfl fun j hj => ite_eq_right (by rintro rfl; contradiction)
  rw [hh,← mul_prod_erase _ a.p (mem_insert_self i U),erase_insert_eq_erase,
    mul_div_cancel_left₀ _ hp.ne']

def high (a : Coin) (n k : ℕ) := max (a.p k) (a.p (n-k))

lemma high_bound (a : Coin) (n k : ℕ) : high a n k ≤ 1 :=
  max_le (a.bound _) (a.bound _)

lemma score (a : Coin) (n k : ℕ) : a.prob n k = a.p (pick a n k)*high a n k := by
  unfold pick high Coin.prob
  split_ifs with h
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h),mul_comm]

lemma pin_else (a : Coin) (hi : i ∈ slots n) (hj : j ∈ slots n) (hne : j ≠ i) :
    (pin a (pick a n i)).prob n j = a.prob n j := by
  have := (slot n i).mp hi
  have := (slot n j).mp hj
  unfold pick
  split <;> simp only [pin,Coin.prob,ite_eq_right (by omega : j ≠ i),
    ite_eq_right (by omega : n-j ≠ i),ite_eq_right (by omega : j ≠ n-i),
    ite_eq_right (by omega : n-j ≠ n-i)]

lemma pin_self (a : Coin) (hi : i ∈ slots n) :
    (pin a (pick a n i)).prob n i = high a n i := by
  have := (slot n i).mp hi
  unfold pick high
  split_ifs with h
  · simp [pin,Coin.prob,show n-i ≠ i by omega,max_eq_right h]
  · simp [pin,Coin.prob,show i ≠ n-i by omega,max_eq_left (le_of_not_ge h)]

lemma pin_total (a : Coin) (hi : i ∈ slots n) :
    (pin a (pick a n i)).total n = a.total n + high a n i - a.prob n i := by
  rw [Coin.total,Coin.total,← add_sum_erase _ _ hi,← add_sum_erase _ (a.prob n) hi,
    pin_self a hi]
  have h := sum_congr (s₁ := (slots n).erase i) rfl (fun j hj =>
    pin_else a hi (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  rw [h]
  ring

end Erdos749.Moment.SevenDebt
