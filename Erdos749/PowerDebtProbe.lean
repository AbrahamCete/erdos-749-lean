import Erdos749.PowerDebtSide
import Erdos749.PowerDebtSix

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.PowerDebt

/-! Under the product moment equations, forcing two distinct hits
shifts the centred count by almost two, not merely by one. -/

variable {a : Coin} {n N j : ℕ} {S T : Finset ℕ} {v : Weights}

def shift (a : Coin) (S T : Finset ℕ) :=
  energy a (S \ T) + (∑ i ∈ S ∩ T, (1-a.p i))^2

lemma shift_le (a : Coin) (S T) :
    shift a S T ≤ energy a S + ((S ∩ T).card : ℝ)^2 := by
  refine add_le_add (sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ =>
    (var_range a i).1) (pow_le_pow_left₀
      (sum_nonneg fun i _ => sub_nonneg.mpr (a.bound i)) ?_ 2)
  simpa using sum_le_sum (s := S ∩ T) fun i _ => sub_le_self (1:ℝ) (a.pos i)

lemma shift_ge (a : Coin) (S T : Finset ℕ) (h : ∀ i ∈ S, a.p i ≤ 1/1000)
    (hc : (S ∩ T).card ≤ 2) :
    energy a S + ((S ∩ T).card : ℝ)^2 - 1/10 ≤ shift a S T := by
  have he : energy a (S \ T) + energy a (S ∩ T) = energy a S := by
    have hset : S \ (S ∩ T) = S \ T := by ext i; simp
    rw [← hset]
    exact sum_sdiff inter_subset_left
  have hb : ((S ∩ T).card : ℝ) ≤ 2 := by exact_mod_cast hc
  have hm : mass a (S ∩ T) ≤ 1/500 := by
    have hu := sum_le_sum (s := S ∩ T) fun i hi => h i (mem_inter.mp hi).1
    rw [sum_const,nsmul_eq_mul] at hu
    unfold mass
    linarith only [hu,hb]
  unfold shift
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  change _ ≤ _ + (_ - mass a (S ∩ T))^2
  linarith only [he,(energy_le a (S ∩ T)).2,hm,sq_nonneg (mass a (S ∩ T)),
    mul_le_mul_of_nonneg_right hb (mass_pos a (S ∩ T))]

def stat (a : Coin) (n j : ℕ) (F : Finset ℕ) :=
  fall j (count n F) * drift a (side a n) F ^ 2

lemma measure_stat (h : Vertices a n N v) (hj : j ≤ 2) :
    avg N v (stat a n j) =
      (j.factorial:ℝ) * ∑ U ∈ powersetCard j (slots n),
        shift a (side a n) (ends n U) * a.cost n U := by
  have he (F) : stat a n j F = (j.factorial:ℝ) *
      ∑ U ∈ powersetCard j (slots n), test U (hits n F) * drift a (side a n) F ^ 2 := by
    rw [stat,count,fall_eq (B := slots n) (S := hits n F) (filter_subset _ _),
      ← Finset.sum_mul,mul_assoc]
  rw [funext he]
  have hr (f : Finset ℕ → ℝ) : avg N v (fun F => (j.factorial:ℝ) * f F) =
      (j.factorial:ℝ) * avg N v f := by
    simp only [avg,mul_left_comm (v _) (j.factorial:ℝ),← Finset.mul_sum]
  rw [hr,avg_sum]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨hu,hh⟩ := mem_powersetCard.mp hU
  have hk : (ends n U).card ≤ 4 := by
    unfold ends
    exact (card_union_le _ _).trans ((Nat.add_le_add (le_refl _) card_image_le).trans
      (by omega))
  have ht (F : Finset ℕ) : test U (hits n F) = test (ends n U) F := by
    simp only [test,← ends_sub hu]
  simp only [ht]
  rw [force_second h (side_sub _ h.length) (ends_range h.length hu) hk,ends_prod hu]
  rfl

lemma marked_stat (h : Vertices a n N v) (hl : Small a n) (hj : j ≤ 2) :
    let b := energy a (side a n) + (j:ℝ)^2
    (b-1/10) * Cubic.moment a j n ≤ avg N v (stat a n j) ∧
      avg N v (stat a n j) ≤ b * Cubic.moment a j n := by
  rw [measure_stat h hj,elem_eq]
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
    exact shift_ge a _ _ (fun i hi => hl.selected hi) ((hc U hu).trans_le hj)
  · rw [mul_left_comm (_ + _),Finset.mul_sum _ _ (_ + _)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun U hu => ?_) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (a.cost_pos _ _)
    rw [← hc U hu]
    exact shift_le a _ _

end Erdos749.Moment.PowerDebt
