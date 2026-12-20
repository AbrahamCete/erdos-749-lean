import Erdos749.MarkedProjection

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.PowerDebt

/-! Test the two middle levels with the square of a centred count of
individual endpoints. Only six vertex marginals are needed, including
for the tail of the test. -/

variable {a : Coin} {n N i k : ℕ} {v : Weights} {S T : Finset ℕ}

def avg (N : ℕ) (v : Weights) (f : Finset ℕ → ℝ) :=
  ∑ F ∈ (range N).powerset, v F * f F

def noise (a : Coin) (i : ℕ) (F : Finset ℕ) := test {i} F - a.p i

def drift (a : Coin) (S F : Finset ℕ) := ∑ i ∈ S, noise a i F

def mass (a : Coin) (S : Finset ℕ) := ∑ i ∈ S, a.p i

def var (a : Coin) (i : ℕ) := a.p i * (1-a.p i)

def energy (a : Coin) (S : Finset ℕ) := ∑ i ∈ S, var a i

lemma avg_sum {ι : Type} (N) (v : Weights) (B : Finset ι) (f : ι → Finset ℕ → ℝ) :
    avg N v (fun F => ∑ i ∈ B, f i F) = ∑ i ∈ B, avg N v (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [sum_comm]

lemma noise_le (a : Coin) (i F) : |noise a i F| ≤ 1 := by
  rw [abs_le]
  have := a.bound i
  have := a.pos i
  unfold noise test
  split <;> constructor <;> linarith

lemma noise_squared (a : Coin) (i F) :
    noise a i F ^ 2 = (1-2*a.p i)*noise a i F + var a i := by
  unfold noise test var
  split <;> ring

lemma var_range (a : Coin) (i) : 0 ≤ var a i ∧ var a i ≤ a.p i :=
  ⟨mul_nonneg (a.pos i) (sub_nonneg.mpr (a.bound i)),
    mul_le_of_le_one_right (a.pos i) (sub_le_self _ (a.pos i))⟩

lemma mass_pos (a : Coin) (S) : 0 ≤ mass a S := sum_nonneg fun i _ => a.pos i

lemma energy_le (a : Coin) (S) : 0 ≤ energy a S ∧ energy a S ≤ mass a S :=
  ⟨sum_nonneg fun i _ => (var_range a i).1,sum_le_sum fun i _ => (var_range a i).2⟩

lemma norm (h : Vertices a n N v) : ∑ F ∈ (range N).powerset, v F = 1 := by
  simpa [test] using h.match6 ∅ (empty_subset _) (by simp)

lemma noise_test (a : Coin) (i T F) :
    noise a i F * test T F = test (insert i T) F - a.p i * test T F := by
  simp only [noise,sub_mul,test,singleton_subset_iff,insert_subset_iff]
  split_ifs <;> simp_all

lemma cancel_one (h : Vertices a n N v) (hi : i ∈ range N) (hs : S ⊆ range N)
    (ht : T ⊆ range N) (his : i ∉ S) (hit : i ∉ T) (hk : T.card + k < 6) :
    avg N v (fun F => noise a i F * test T F * drift a S F ^ k) = 0 := by
  induction k generalizing T with
  | zero =>
    simp only [avg,pow_zero,mul_one,noise_test,mul_sub,mul_left_comm (v _) (a.p i),
      sum_sub_distrib,← Finset.mul_sum,h.match6 _ ht (by omega),
      h.match6 _ (insert_subset hi ht) (by rw [card_insert_of_notMem hit]; omega),
      prod_insert hit,sub_self]
  | succ k ih =>
    have he (F) :
        noise a i F * test T F * drift a S F ^ (k+1) =
          ∑ j ∈ S, (noise a i F * test (insert j T) F * drift a S F^k -
            a.p j * (noise a i F * test T F * drift a S F^k)) := by
      conv_lhs => rw [pow_succ]; arg 2; arg 2; unfold drift
      rw [Finset.mul_sum,Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      linear_combination noise a i F * drift a S F ^ k * noise_test a j T F
    simp only [he]
    rw [avg_sum]
    refine sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := by rintro rfl; contradiction
    have hcard := card_insert_le j T
    have h1 := ih (insert_subset (hs hj) ht) (by simp [hij,hit]) (by omega)
    have h2 := ih ht hit (by omega)
    unfold avg at h1 h2 ⊢
    simp only [mul_sub,mul_left_comm (v _) (a.p j),sum_sub_distrib,← Finset.mul_sum,
      h1,h2,mul_zero,sub_zero]

lemma cancel_sq (h : Vertices a n N v) (hi : i ∈ range N) (hs : S ⊆ range N)
    (ht : T ⊆ range N) (his : i ∉ S) (hit : i ∉ T) (hk : T.card + k < 6) :
    avg N v (fun F => noise a i F ^ 2 * test T F * drift a S F ^ k) =
      var a i * avg N v (fun F => test T F * drift a S F ^ k) := by
  rw [← zero_add (var a i * _),← mul_zero (1-2*a.p i),
    ← cancel_one h hi hs ht his hit hk]
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun F _ => by simp only [noise_squared]; ring


lemma mean_zero (h : Vertices a n N v) (hs : S ⊆ range N)
    (ht : T ⊆ range N) (hd : Disjoint S T) (hk : T.card ≤ 4) :
    avg N v (fun F => test T F * drift a S F) = 0 := by
  simp only [drift,Finset.sum_mul,mul_comm (test T _)]
  rw [avg_sum]
  exact sum_eq_zero fun i hi => by
    simpa using cancel_one (k := 0) h (hs hi) (empty_subset _) ht (notMem_empty _)
      (disjoint_left.mp hd hi) (by omega)

lemma remove (a : Coin) {i : ℕ} (hi : i ∈ S) (F : Finset ℕ) :
    drift a S F = noise a i F + drift a (S.erase i) F :=
  (add_sum_erase _ _ hi).symm

lemma second (h : Vertices a n N v) (hs : S ⊆ range N)
    (ht : T ⊆ range N) (hd : Disjoint S T) (hk : T.card ≤ 4) :
    avg N v (fun F => test T F * drift a S F ^ 2) =
      energy a S * (∏ i ∈ T, a.p i) := by
  have he (F) : test T F * drift a S F ^ 2 =
      ∑ i ∈ S, noise a i F * test T F * drift a S F := by
    rw [← sum_mul,← sum_mul]
    unfold drift
    ring
  simp only [he]
  rw [avg_sum,energy,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := disjoint_left.mp hd hi
  have hs' := (erase_subset i S).trans hs
  have h1 := cancel_one (k := 1) h (hs hi) hs' ht (notMem_erase i S) hi' (by omega)
  have h2 := cancel_sq (k := 0) h (hs hi) hs' ht (notMem_erase i S) hi' (by omega)
  simp only [avg,pow_one,pow_zero,mul_one,h.match6 _ ht (by omega)] at h1 h2
  rw [← h2,← add_zero (∑ _ ∈ _, _),← h1,avg,← sum_add_distrib]
  exact sum_congr rfl fun F _ => by simp only [remove _ hi]; ring

lemma force_second (h : Vertices a n N v) (hs : S ⊆ range N)
    (ht : T ⊆ range N) (hk : T.card ≤ 4) :
    avg N v (fun F => test T F * drift a S F ^ 2) =
      (energy a (S \ T) + (∑ i ∈ S ∩ T, (1 - a.p i))^2) * (∏ i ∈ T, a.p i) := by
  let c := ∑ i ∈ S ∩ T, (1 - a.p i)
  have hd : Disjoint (S \ T) T := sdiff_disjoint
  have hs' := (sdiff_subset (s := S) (t := T)).trans hs
  rw [add_mul,← second h hs' ht hd hk,← h.match6 _ ht (by omega)]
  have he := mean_zero h hs' ht hd hk
  unfold avg at he ⊢
  rw [← add_zero ((∑ F ∈ (range N).powerset, v F * (test T F * drift a (S \ T) F ^ 2)) + _),
    ← mul_zero (2*c),← he, Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  by_cases hh : T ⊆ F
  · have hb : drift a S F = drift a (S \ T) F + c := by
      unfold drift
      have hset : S \ (S ∩ T) = S \ T := by ext i; simp
      rw [← sum_sdiff (inter_subset_left (s₁ := S) (s₂ := T)), hset]
      congr 1
      exact sum_congr rfl fun i hi => by
        simp [noise,test,hh (mem_inter.mp hi).2]
    simp only [hb]
    unfold c
    ring
  · simp [test,hh]

end Erdos749.Moment.PowerDebt
