import Erdos749.ReefStack

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable (ρ : Fin n → ℕ) (I : Finset (Fin n)) (e : Fin n → ℕ)
def circumference := ∏ i ∈ I, ρ i
def volume := ∏ i, (ρ i)^(e i)
def bump (I : Finset (Fin n)) (e : Fin n → ℕ) := fun i =>
  if i ∈ I then e i + 1 else e i
def weight (i : Fin n) := ∏ j ∈ univ.erase i, (ρ j)^(e j)
def press (x : Fin n → ℕ) := ∑ i, weight ρ e i * x i

lemma pay (i : Fin n) :
    ρ i ^ (bump I e i) = (if i ∈ I then ρ i else 1) * (ρ i)^(e i) := by
  by_cases h : i ∈ I <;> simp [bump,h,pow_succ']

lemma volume_bump : volume ρ (bump I e) = circumference ρ I * volume ρ e := by
  unfold volume circumference
  simp_rw [pay]
  rw [prod_mul_distrib,prod_ite_mem,univ_inter]

lemma weight_bump (i : Fin n) :
    weight ρ (bump I e) i = (∏ j ∈ I.erase i, ρ j) * weight ρ e i := by
  unfold weight
  simp_rw [pay]
  rw [prod_mul_distrib,prod_ite_mem]
  congr 2
  ext j
  simp

lemma weight_paid (i : Fin n) :
    weight ρ (bump I e) i * (if i ∈ I then ρ i else 1) =
      circumference ρ I * weight ρ e i := by
  rw [weight_bump,mul_right_comm,circumference]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi,mul_comm _ (ρ i),mul_prod_erase _ _ hi]
  · rw [ite_eq_right hi,mul_one,erase_eq_of_notMem hi]

lemma circumference_div {i : Fin n} (hi : i ∈ I) : ρ i ∣ circumference ρ I :=
  dvd_prod_of_mem _ hi

lemma circumference_pos (h : ∀ i, 0 < ρ i) : 0 < circumference ρ I :=
  prod_pos fun i _ => h i

lemma weight_div {i j : Fin n} (hi : i ∈ I) (hn : i ≠ j) :
    ρ i ∣ weight ρ (bump I e) j := by
  rw [weight_bump]
  exact (dvd_prod_of_mem ρ (mem_erase.mpr ⟨hn,hi⟩)).trans (dvd_mul_right ..)

lemma press_coord {i : Fin n} (hi : i ∈ I) (x : Fin n → ℕ) :
    press ρ (bump I e) x ≡ weight ρ (bump I e) i*x i [MOD ρ i] := by
  rw [press,← add_sum_erase _ _ (mem_univ i)]
  refine (Nat.ModEq.add_left _ (b := 0) ?_).trans (by rw [add_zero])
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_sum fun j hj =>
      (weight_div ρ I e hi (Ne.symm (mem_erase.mp hj).1)).trans (dvd_mul_right ..))

end Erdos749.Reef
