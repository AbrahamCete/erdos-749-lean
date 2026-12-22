import Erdos749.AtollPrimes

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Atoll
open Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable (e : Register t n)

def weight (i : Fin n) : ℕ := (e i).val.totient
def indicator (p : ℕ) (i : Fin n) : ℝ := if (e i).val ∣ t/p then 1 else 0
def count (P : Finset ℕ) (i : Fin n) := (P.filter fun p => (e i).val ∣ t/p).card
def average (v : Fin n → ℝ) := ∑ i, (weight e i:ℝ) * v i

theorem measure (ht : 0 < t) (hj : 0 < j) (hd : j ∣ t) :
    ∑ i ∈ island e j, weight e i = j := by
  trans ∑ i ∈ j.divisors, i.totient
  · refine sum_bij (fun i _ => (e i).val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; exact Nat.mem_divisors.mpr ⟨(includes ..).mp hi,hj.ne'⟩
    · intro i _ l _ he;exact e.injective (Subtype.ext he)
    · intro l hl
      obtain ⟨i,he⟩ := e.surjective ⟨l,Nat.divisors_subset_of_dvd ht.ne' hd hl⟩
      have ha : (e i).val=l := by rw [he]
      exact ⟨i,(includes ..).mpr (by rw [ha];exact (Nat.mem_divisors.mp hl).1),ha⟩
  exact Nat.sum_totient _

lemma total (ht : 0 < t) : (∑ i, (weight e i:ℝ)) = t := by
  have hh := measure e ht ht dvd_rfl
  rw [island_full] at hh
  exact_mod_cast hh

lemma count_eq (P : Finset ℕ) (i : Fin n) :
    (count e P i:ℝ) = ∑ p ∈ P, indicator e p i := by
  simp only [count,card_filter,indicator,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one]

lemma avg_sum (P : Finset ℕ) (v : ℕ → Fin n → ℝ) :
    average e (fun i => ∑ p ∈ P, v p i) = ∑ p ∈ P, average e (v p) := by
  simp only [average,mul_sum]
  rw [sum_comm]

lemma one (ht : 0 < t) (hd : p ∣ t) :
    average e (indicator e p) = (t:ℝ) * (1/p) := by
  have hp := Nat.pos_of_dvd_of_pos hd ht
  have hh := measure e ht (Nat.div_pos (Nat.le_of_dvd ht hd) hp) (Nat.div_dvd_of_dvd hd)
  have he : average e (indicator e p) = ↑(t/p) := by
    conv_rhs => rw [← hh]
    simp [average,indicator,island,sum_filter]
  rw [he,mul_one_div,eq_div_iff (by exact_mod_cast hp.ne' : (p:ℝ) ≠ 0)]
  exact_mod_cast Nat.div_mul_cancel hd

lemma inter (h : Nat.Coprime p j) (hp : p ∣ t) (hj : j ∣ t) (i : Fin n) :
    indicator e p i * indicator e j i = indicator e (p*j) i := by
  have hd := frequency e i
  have he : (e i).val ∣ t/(p*j) ↔ (e i).val ∣ t/p ∧ (e i).val ∣ t/j := by
    have same {q} (hq : q ∣ t) : (e i).val ∣ t/q ↔ q ∣ t/(e i).val := by
      rw [Nat.dvd_div_iff_mul_dvd hq,Nat.dvd_div_iff_mul_dvd hd,mul_comm]
    rw [same (h.mul_dvd_of_dvd_of_dvd hp hj),same hp,same hj]
    exact ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
      fun hc => h.mul_dvd_of_dvd_of_dvd hc.1 hc.2⟩
  simp only [indicator,he]
  split_ifs <;> simp_all

end Erdos749.Atoll
