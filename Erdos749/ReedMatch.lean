import Erdos749.ReedRoll

/-!
Test a random vertex set against arbitrary finite hypergraphs. It is
matchings rather than edges that have independent success indicators.
The same independence gives the missing-sum estimate.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Draw
open Real

variable {V I : Type*} (D : Draw V) (G : Finset I) (U : I → Finset V)

def lists := G.powerset.filter fun J : Finset I => (J : Set I).PairwiseDisjoint U

@[simp] theorem mem_lists {J : Finset I} :
    J ∈ lists G U ↔ J ⊆ G ∧ (J : Set I).PairwiseDisjoint U := by
  simp [lists]

def mass : ℝ := ∑ i ∈ G, D.chance (U i)

def stake (z : ℝ) (J : Finset I) (S : Finset V) : ℝ :=
  z ^ #J * win (J.biUnion U) S

lemma stake_ev (z : ℝ) {J : Finset I} (hJ : J ∈ lists G U)
    (hu : ∀ i ∈ G, U i ⊆ D.pool) :
    D.avg (stake U z J) = ∏ i ∈ J, z * D.chance (U i) := by
  obtain ⟨hs,hd⟩ := (mem_lists G U).mp hJ
  have he : J.biUnion U ⊆ D.pool := biUnion_subset.mpr fun i hi => hu i (hs hi)
  unfold stake
  rw [scale, win_prob _ he, chance, prod_biUnion hd, prod_mul_distrib, prod_const]
  rfl

def bank (z : ℝ) (S : Finset V) : ℝ :=
  ∑ J ∈ lists G U, stake U z J S

lemma bank_ev (z : ℝ) (hu : ∀ i ∈ G, U i ⊆ D.pool) :
    D.avg (bank G U z) = ∑ J ∈ lists G U, ∏ i ∈ J, z * D.chance (U i) := by
  unfold bank
  rw [sum]
  exact sum_congr rfl fun _ hj => D.stake_ev G U z hj hu

lemma stake_nn {z : ℝ} (hz : 0 ≤ z) (J : Finset I) (S : Finset V) :
    0 ≤ stake U z J S :=
  mul_nonneg (pow_nonneg hz _) (by unfold win; split <;> norm_num)

lemma bank_nn {z : ℝ} (hz : 0 ≤ z) (S : Finset V) : 0 ≤ bank G U z S :=
  sum_nonneg fun J _ => stake_nn U hz J S

lemma bank_bound {z : ℝ} (hz : 0 ≤ z) (hu : ∀ i ∈ G, U i ⊆ D.pool) :
    D.avg (bank G U z) ≤ exp (z * D.mass G U) := by
  rw [bank_ev D G U z hu, mass, Finset.mul_sum, exp_sum]
  refine le_trans (b := ∑ J ∈ G.powerset, ∏ i ∈ J, z * D.chance (U i)) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ =>
      prod_nonneg fun _ _ => mul_nonneg hz (D.chance_pos _)
  · rw [← prod_add_one]
    exact prod_le_prod₀ (fun i _ =>
      add_nonneg (mul_nonneg hz (D.chance_pos _)) zero_le_one) fun _ _ => add_one_le_exp _

lemma income {z : ℝ} (hz : 0 ≤ z) {J : Finset I} {S : Finset V}
    (hJ : J ∈ lists G U) (hS : ∀ i ∈ J, U i ⊆ S) :
    (z + 1) ^ #J ≤ bank G U z S := by
  have h : J.powerset ⊆ lists G U := by
    obtain ⟨h₁,h₂⟩ := (mem_lists G U).mp hJ
    exact fun L hL => (mem_lists G U).mpr
      ⟨(mem_powerset.mp hL).trans h₁,h₂.subset (mem_powerset.mp hL)⟩
  refine le_trans (b := ∑ L ∈ J.powerset, stake U z L S) ?_
    (sum_le_sum_of_subset_of_nonneg h fun L _ _ => stake_nn U hz L S)
  rw [← prod_const, prod_add_one]
  refine le_of_eq (sum_congr rfl fun L hL => ?_)
  have hs : L.biUnion U ⊆ S :=
    biUnion_subset.mpr fun i hi => hS i (mem_powerset.mp hL hi)
  rw [prod_const, stake, win, ite_eq_left hs, mul_one]

def fee (t L : ℝ) (S : Finset V) : ℝ :=
  exp (-L - (exp t - 1) * D.mass G U) * bank G U (exp t - 1) S

lemma fee_pos {t : ℝ} (ht : 0 ≤ t) (L : ℝ) (S : Finset V) : 0 ≤ D.fee G U t L S :=
  mul_nonneg (exp_pos _).le (bank_nn G U (sub_nonneg.mpr (one_le_exp ht)) _)

lemma cheap {t : ℝ} (ht : 0 ≤ t) (L : ℝ) (hu : ∀ i ∈ G, U i ⊆ D.pool) :
    D.avg (D.fee G U t L) ≤ exp (-L) := by
  unfold fee
  rw [scale]
  refine (mul_le_mul_of_nonneg_left (D.bank_bound G U
    (sub_nonneg.mpr (one_le_exp ht)) hu) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]

lemma funded {t L : ℝ} (ht : 0 ≤ t) {S : Finset V} (hp : D.fee G U t L S < 1)
    {J : Finset I} (hJ : J ∈ lists G U) (hS : ∀ i ∈ J, U i ⊆ S) :
    t * #J < L + (exp t - 1) * D.mass G U := by
  have hc := income G U (sub_nonneg.mpr (one_le_exp ht)) hJ hS
  rw [sub_add_cancel, ← exp_nat_mul] at hc
  have hm := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (exp_pos _).le) hp
  rw [← exp_add, exp_lt_one_iff] at hm
  linarith

def missed (S : Finset V) : ℝ := if ∃ i ∈ G, U i ⊆ S then 0 else 1

lemma missed_nn (S : Finset V) : 0 ≤ missed G U S := by
  unfold missed
  split <;> norm_num

lemma avoid (S : Finset V) : missed G U S =
    ∑ J ∈ G.powerset, stake U (-1) J S := by
  have he : missed G U S = ∏ i ∈ G, (-1 * win (U i) S + 1) := by
    unfold missed
    split
    · next h =>
      obtain ⟨i,hi,hu⟩ := h
      exact (prod_eq_zero hi (by simp [win,hu])).symm
    · next h =>
      push Not at h
      exact (prod_eq_one fun i hi => by simp [win,h i hi]).symm
  rw [he, prod_add_one]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib, prod_const, stake]
  simp only [win, prod_boole, biUnion_subset]

theorem miss (hd : (G : Set I).PairwiseDisjoint U) (hu : ∀ i ∈ G, U i ⊆ D.pool) :
    D.avg (missed G U) ≤ exp (-D.mass G U) := by
  have hs : lists G U = G.powerset := by
    exact filter_true_of_mem fun J hJ => hd.subset (mem_powerset.mp hJ)
  have he : missed G U = bank G U (-1) := by
    funext S
    rw [avoid,bank,hs]
  rw [he, bank_ev D G U (-1) hu, hs, ← prod_add_one, mass, ← Finset.sum_neg_distrib,
    exp_sum]
  simp only [neg_one_mul]
  exact prod_le_prod₀ (fun i _ => by linarith [D.chance_le (U i)]) fun _ _ => add_one_le_exp _

end Draw

end Erdos749.Reed
