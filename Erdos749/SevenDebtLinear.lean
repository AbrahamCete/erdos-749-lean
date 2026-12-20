import Erdos749.SevenDebtPeak

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked Erdos749.Moment.PowerDebt
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.SevenDebt

/-! The derivative of the extremal cubic at mean two is nonzero.
A centred linear statistic therefore detects the intermediate counts. -/

variable {a : Coin} {n N j : ℕ} {S T : Finset ℕ} {v : Weights}

def boost (a : Coin) (S T : Finset ℕ) := ∑ i ∈ S ∩ T, (1-a.p i)

lemma Seven.force_first (h : Seven a n N v) (hs : S ⊆ range N)
    (ht : T ⊆ range N) (hk : T.card ≤ 6) :
    avg N v (fun F => test T F * drift a S F) =
      boost a S T * (∏ i ∈ T, a.p i) := by
  have he (F : Finset ℕ) : test T F * drift a S F = ∑ i ∈ S, noise a i F * test T F := by
    rw [mul_comm,drift,Finset.sum_mul]
  have hx : S ∩ T = S.filter (· ∈ T) := by ext; simp
  rw [funext he,avg_sum,boost,hx,sum_filter,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [avg,noise_test,mul_sub,mul_left_comm (v _) (a.p i),sum_sub_distrib,
    ← Finset.mul_sum,h.match7 _ (insert_subset (hs hi) ht)
      ((card_insert_le _ _).trans (by omega)),h.match6 _ ht hk]
  by_cases hh : i ∈ T
  · rw [insert_eq_of_mem hh,ite_eq_left hh]
    ring
  · rw [prod_insert hh,ite_eq_right hh,zero_mul,sub_self]

lemma boost_le (a : Coin) (S T) : boost a S T ≤ ((S ∩ T).card : ℝ) := by
  simpa [boost] using sum_le_sum (s := S ∩ T) fun i _ => sub_le_self (1:ℝ) (a.pos i)

lemma boost_ge (a : Coin) (S T : Finset ℕ) (h : ∀ i ∈ S, a.p i ≤ 1/1000)
    (hc : (S ∩ T).card ≤ 3) : ((S ∩ T).card : ℝ) - 1/10 ≤ boost a S T := by
  have hb : ((S ∩ T).card : ℝ) ≤ 3 := by exact_mod_cast hc
  have hu := sum_le_sum (s := S ∩ T) fun i hi => h i (mem_inter.mp hi).1
  rw [sum_const,nsmul_eq_mul] at hu
  rw [boost,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [hu,hb]

def firstStat (a : Coin) (n j : ℕ) (F : Finset ℕ) :=
  fall j (count n F) * drift a (side a n) F

lemma measure_firstStat (h : Seven a n N v) (hj : j ≤ 3) :
    avg N v (firstStat a n j) =
      (j.factorial:ℝ) * ∑ U ∈ powersetCard j (slots n),
        boost a (side a n) (ends n U) * a.cost n U := by
  have he (F) : firstStat a n j F = (j.factorial:ℝ) *
      ∑ U ∈ powersetCard j (slots n), test U (hits n F) * drift a (side a n) F := by
    rw [firstStat,count,fall_eq (B := slots n) (S := hits n F) (filter_subset _ _),
      ← Finset.sum_mul,mul_assoc]
  rw [funext he]
  have hr (f : Finset ℕ → ℝ) : avg N v (fun F => (j.factorial:ℝ) * f F) =
      (j.factorial:ℝ) * avg N v f := by
    simp only [avg,mul_left_comm (v _) (j.factorial:ℝ),← Finset.mul_sum]
  rw [hr,avg_sum]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨hu,hh⟩ := mem_powersetCard.mp hU
  have hk : (ends n U).card ≤ 6 := by
    unfold ends
    exact (card_union_le _ _).trans ((Nat.add_le_add (le_refl _) card_image_le).trans
      (by omega))
  have ht (F : Finset ℕ) : test U (hits n F) = test (ends n U) F := by
    simp only [test,← ends_sub hu]
  simp only [ht]
  rw [h.force_first (side_sub _ h.length) (ends_range h.length hu) hk,ends_prod hu]
  rfl

lemma marked_firstStat (h : Seven a n N v) (hl : Small a n) (hj : j ≤ 3) :
    let b := (j:ℝ)
    (b-1/10) * Cubic.moment a j n ≤ avg N v (firstStat a n j) ∧
      avg N v (firstStat a n j) ≤ b * Cubic.moment a j n := by
  rw [measure_firstStat h hj,elem_eq]
  dsimp only [elem]
  have hc (U) (hu : U ∈ powersetCard j (slots n)) :
      (side a n ∩ ends n U).card = j := by
    obtain ⟨hu,hh⟩ := mem_powersetCard.mp hu
    rw [paired a hu,card_image_of_injOn ((pick_inj a n).mono (by exact_mod_cast hu)),hh]
  constructor
  · rw [mul_left_comm,Finset.mul_sum _ _ (_ - 1/10)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun U hu => ?_) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (a.cost_pos _ _)
    rw [← hc U hu]
    exact boost_ge a _ _ (fun i hi => hl.selected hi) ((hc U hu).trans_le hj)
  · rw [mul_left_comm (j:ℝ),Finset.mul_sum _ _ (j:ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun U hu => ?_) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (a.cost_pos _ _)
    rw [← hc U hu]
    exact boost_le a _ _

end Erdos749.Moment.SevenDebt
