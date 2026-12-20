import Erdos749.CoinLimit

/-!
Interface to the exact ordered representation function. The strict-pair
count is its integer half and the odd bit is the diagonal coin. These
support a polynomial of the count on each parity separately.
-/

open Filter Finset Real AdditiveCombinatorics
open scoped Topology
noncomputable section
namespace Erdos749.Moment

def diag (n : ℕ) (F : Finset ℕ) : ℕ := if n%2 = 0 ∧ n/2 ∈ F then 1 else 0

lemma ordered (F : Finset ℕ) (n : ℕ) :
    sumRep (F : Set ℕ) n = 2 * count n F + diag n F := by
  let f := fun i => if i ∈ F ∧ n-i ∈ F then (1:ℝ) else 0
  have he : (sumRep (F : Set ℕ) n:ℝ) = ∑ i ∈ range (n+1), f i := by
    rw [sumRep_def, card_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [f]
  rw [halve n f (fun i hi => by simp [f,Nat.sub_sub_self hi,and_comm])] at he
  have hh : ∑ i ∈ slots n, f i = (count n F:ℝ) := by
    simp [f, count, hits]
  have hc : center f n = (diag n F:ℝ) := by
    unfold center diag f
    by_cases h : n%2 = 0
    · simp [h, show n-n/2 = n/2 by omega]
    · simp [h]
  rw [hh,hc] at he
  exact_mod_cast he

lemma count_next (n m : ℕ) (F : Finset ℕ) (h : n < m) :
    count n (insert m F) = count n F := by
  have he : hits n (insert m F) = hits n F := by
    ext x; simp [hits,slots]; grind
  rw [count,he]; rfl

lemma count_central (n : ℕ) (F : Finset ℕ) (h : n%2 = 0) :
    count n (insert (n/2) F) = count n F := by
  have he : hits n (insert (n/2) F) = hits n F := by
    ext x; simp [hits,slots]; grind
  rw [count,he]; rfl

lemma fac_stable (b : Coin) (j : ℕ) {n m : ℕ} (hm : n < m) :
    b.fac (range m) j n = b.fac (range (n+1)) j n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih, range_add_one, Coin.fac, Coin.step _ _ (by simp)]
    simp only [count_next n m _ hm]
    unfold Coin.fac
    ring

abbrev Key := Bool × ℕ

def obs (k : Key) (r : ℕ) :=
  if k.1 then (↑(r%2):ℝ) * fall k.2 (r/2) else fall k.2 (r/2)

def model (u : ℝ) (k : Key) := if k.1 then 0 else u^k.2

def reading (n : ℕ) (k : Key) (F : Finset ℕ) := obs k (sumRep (F : Set ℕ) n)

def midProb (b : Coin) (n : ℕ) := if n%2 = 0 then b.p (n/2) else 0

lemma reading_eq (n : ℕ) (k : Key) (F : Finset ℕ) :
    reading n k F =
      if k.1 then (diag n F:ℝ) * fall k.2 (count n F) else fall k.2 (count n F) := by
  unfold reading obs
  rw [ordered]
  have hd : diag n F ≤ 1 := by unfold diag; split <;> simp
  rw [show (2*count n F + diag n F)%2 = diag n F by omega,
    show (2*count n F + diag n F)/2 = count n F by omega]

lemma readout (b : Coin) (k : Key) {n m : ℕ} (h : n < m) :
    b.E (range m) (reading n k) =
      (if k.1 then midProb b n else 1) * b.fac (range (n+1)) k.2 n := by
  rw [← fac_stable b k.2 h]
  rcases k with ⟨a,j⟩
  cases a with
  | false => simp [Coin.fac, funext (reading_eq n (false,j))]
  | true =>
    simp only [funext (reading_eq n (true,j)), ite_true, midProb, Coin.fac, diag]
    by_cases he : n%2 = 0
    · simp only [he, true_and, ite_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
        one_mul,zero_mul]
      exact b.factor (mem_range.mpr (by omega : n/2 < m)) _ fun F => by
        rw [count_central n F he]
    · simp [he,Coin.const]

theorem readout_limit {u : ℝ} (hu : 0 ≤ u) (k : Key) :
    Tendsto (fun n => (profile u).E (range (n+1)) (reading n k)) atTop (𝓝 (model u k)) := by
  have ht : Tendsto (midProb (profile u)) atTop (𝓝 0) := by
    have hu' : Tendsto (fun n : ℕ => √(2*u)*central (n/2)) atTop (𝓝 0) := by
      simpa using central_half_zero.const_mul (√(2*u))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu' ?_ ?_
    · intro n
      simp only [midProb]; split; exact (profile u).pos _; exact le_rfl
    · intro n
      unfold midProb
      split
      · exact min_le_right _ _
      · exact mul_nonneg (sqrt_nonneg _) (central_pos _).le
  simp_rw [readout _ _ (Nat.lt_succ_self _)]
  cases he : k.1 with
  | false => simpa [model, he] using factorial_limit hu k.2
  | true => simpa [model, he] using ht.mul (factorial_limit hu k.2)

end Erdos749.Moment
