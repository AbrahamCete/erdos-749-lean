import Erdos749.CoinDraw

/-!
For fixed n the strict unordered pairs on a sum fibre are disjoint.
Expose one hit. Its removal costs at most j times the largest probability
when computing factorial moment j+1.
-/

open Finset
noncomputable section
namespace Erdos749.Moment

def slots (n : ℕ) := range ((n+1)/2)
def hits (n : ℕ) (F : Finset ℕ) := (slots n).filter fun i => i ∈ F ∧ n-i ∈ F
def count (n : ℕ) (F : Finset ℕ) := (hits n F).card

lemma fall_erase (j m : ℕ) :
    0 ≤ fall j m - fall j (m-1) ∧ m * (fall j m - fall j (m-1)) = j * fall j m := by
  cases m with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      have he : fall (j+1) 0 = 0 := by
        rw [fall, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      simp [he]
  | succ m =>
    cases j with
    | zero => simp [fall]
    | succ j =>
      rw [Nat.add_sub_cancel]
      have h := fall_sub j m
      have he : fall (j+1) (m+1) - fall (j+1) m = ((j:ℝ)+1) * fall j m := by linarith
      rw [he, fall_step]
      push_cast
      exact ⟨mul_nonneg (by positivity) (Nat.cast_nonneg _), by ring⟩

lemma erase_budget (w : ℕ → ℝ) (s t : Finset ℕ) (ht : t ⊆ s)
    (j : ℕ) (M : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ M) :
    ((∑ i ∈ s, w i)-j*M) * fall j t.card ≤
      ∑ i ∈ s, w i * fall j (t.erase i).card ∧
    ∑ i ∈ s, w i * fall j (t.erase i).card ≤ (∑ i ∈ s, w i) * fall j t.card := by
  let e := fall j t.card - fall j (t.card-1)
  have he : (∑ i ∈ s, w i * fall j (t.erase i).card) =
      (∑ i ∈ s, w i) * fall j t.card - (∑ i ∈ t, w i)*e := by
    conv_rhs => rhs; lhs; rw [← inter_eq_right.mpr ht, ← sum_ite_mem]
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ t
    · rw [card_erase_of_mem h, ite_eq_left h]; unfold e; ring
    · rw [erase_eq_of_notMem h, ite_eq_right h]; ring
  have he₀ : 0 ≤ e := (fall_erase j t.card).1
  have hu : ∑ i ∈ t, w i ≤ t.card*M := by
    simpa using sum_le_sum (s := t) (fun i hi => (hw i (ht hi)).2)
  have hl := sum_nonneg (s := t) fun i hi => (hw i (ht hi)).1
  rw [he]
  constructor
  · have hh : (t.card:ℝ)*e = j * fall j t.card := (fall_erase _ _).2
    linarith only [mul_le_mul_of_nonneg_right hu he₀, congrArg (fun z => z*M) hh]
  · exact sub_le_self _ (mul_nonneg hl he₀)

lemma expose (j n : ℕ) (F : Finset ℕ) :
    fall (j+1) (count n F) = ∑ i ∈ slots n,
      if i ∈ F ∧ n-i ∈ F then fall j ((hits n F).erase i).card else 0 := by
  rw [← sum_filter]
  change fall (j+1) (count n F) = ∑ i ∈ hits n F, _
  calc
    _ = (count n F:ℝ) * fall j (count n F-1) := by
      cases count n F with
      | zero => rw [fall, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      | succ m => simp only [fall_step, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    _ = _ := by
      symm
      simpa [count] using sum_congr (s₁ := hits n F) (s₂ := hits n F) rfl
        (f := fun i => fall j ((hits n F).erase i).card)
        (g := fun _ => fall j ((hits n F).card-1)) (fun i hi => by rw [card_erase_of_mem hi])

lemma disjoint_slots {n i : ℕ} (hi : i ∈ slots n) (F : Finset ℕ) :
    (hits n (insert i F)).erase i = (hits n F).erase i ∧
      (hits n (insert (n-i) F)).erase i = (hits n F).erase i := by
  simp only [slots, mem_range] at hi
  constructor <;> ext x <;>
    simp only [hits, slots, mem_erase, mem_filter, mem_range, mem_insert] <;> grind

namespace Coin

variable (b : Coin)
def prob (n i : ℕ) := b.p i * b.p (n-i)
def total (n : ℕ) := ∑ i ∈ slots n, b.prob n i
def fac (S : Finset ℕ) (j n : ℕ) := b.E S fun F => fall j (count n F)

lemma fac_step {n : ℕ} {S : Finset ℕ} (h : range (n+1) ⊆ S) (j : ℕ) :
    b.fac S (j+1) n = b.E S (fun F => ∑ i ∈ slots n,
        b.prob n i * fall j ((hits n F).erase i).card) := by
  unfold fac
  simp only [expose, Coin.sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [scale]
  exact pair b (h (mem_range.mpr (by omega))) (h (mem_range.mpr (by omega))) (by omega)
    (fun F => fall j ((hits n F).erase i).card)
    (fun F => by rw [(disjoint_slots hi F).1]) (fun F => by rw [(disjoint_slots hi F).2])

lemma fac_sandwich {n : ℕ} {S : Finset ℕ} (h : range (n+1) ⊆ S) (j : ℕ) {M : ℝ}
    (hu : ∀ i ∈ slots n, b.prob n i ≤ M) :
    (b.total n - j*M) * b.fac S j n ≤ b.fac S (j+1) n ∧
      b.fac S (j+1) n ≤ b.total n * b.fac S j n := by
  have hb (F) := erase_budget (b.prob n) (slots n) (hits n F) (filter_subset _ _) j M
    (fun i hi => ⟨mul_nonneg (b.pos _) (b.pos _),hu i hi⟩)
  rw [fac_step b h j, fac, ← scale, ← scale]
  exact ⟨b.mono _ fun F => (hb F).1, b.mono _ fun F => (hb F).2⟩

end Coin
end Erdos749.Moment
