import Erdos749.Windows

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology
noncomputable section
namespace Erdos749.Abel

/-!
A uniform finite upper majorant for the Abel transform on the window
from 1 - 1/(K+1) to 1 - 1/(N+1). Only finite sums are integrated.
-/

def value (S : Set ℕ) (q : ℝ) := (1-q) * ∑' n : ℕ, hit S n * q^n

def upper (S : Set ℕ) := (𝓝[<] (1:ℝ)).limsup (value S)

def mark (N : ℕ) := 1 - cut N
def arc (K N : ℕ) := Set.Icc (mark K) (mark N)
def mid (S : Set ℕ) (K N : ℕ) (q : ℝ) := ∑ n ∈ Ico K N, hit S n * q^n

def majorant (S : Set ℕ) (K N : ℕ) (q : ℝ) :=
  (K:ℝ) + mid S K N q + pt N * q^N

lemma mark_mono : Monotone mark := fun _ _ h => sub_le_sub_left (Angular.cut_anti h) _

lemma mark_nn (N : ℕ) : 0 ≤ mark N := sub_nonneg.mpr (cut_le N)
lemma mark_lt (N : ℕ) : mark N < 1 := sub_lt_self _ (cut_pos N)

variable {K N : ℕ} {q : ℝ}

lemma arc_mem (hq : q ∈ arc K N) : q ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(mark_nn K).trans hq.1,hq.2.trans_lt (mark_lt N)⟩

lemma bit_bound (S : Set ℕ) (n : ℕ) : hit S n ≤ 1 := by unfold hit; split <;> norm_num

lemma summable (S : Set ℕ) (hq : q ∈ Set.Ico (0:ℝ) 1) :
    Summable (fun n => hit S n * q^n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hit_nn _ n) (pow_nonneg hq.1 _))
    (fun n => mul_le_of_le_one_left (pow_nonneg hq.1 n) (bit_bound _ _))
    (summable_geometric_of_lt_one hq.1 hq.2)

lemma add_complement (S : Set ℕ) (hq : q ∈ Set.Ico (0:ℝ) 1) :
    value S q + value Sᶜ q = 1 := by
  rw [value,value,← mul_add,← (summable S hq).tsum_add (summable Sᶜ hq)]
  have he (n : ℕ) : hit S n * q^n + hit Sᶜ n * q^n = q^n := by
    by_cases h : n ∈ S <;> simp [hit,h]
  simp_rw [he]
  rw [tsum_geometric_of_lt_one hq.1 hq.2,mul_inv_cancel₀ (sub_pos.mpr hq.2).ne']

lemma value_nn (S : Set ℕ) (hq : q ∈ Set.Ico (0:ℝ) 1) : 0 ≤ value S q :=
  mul_nonneg (sub_nonneg.mpr hq.2.le) (tsum_nonneg
    (fun n => mul_nonneg (hit_nn _ n) (pow_nonneg hq.1 _)))

lemma majorant_bound (S : Set ℕ) (hk : K ≤ N) (hq : q ∈ arc K N) :
    value S q * (1-q)⁻¹ ≤ majorant S K N q := by
  obtain ⟨hn,ht⟩ := arc_mem hq
  have hp := sub_pos.mpr ht
  have hd := (summable S (arc_mem hq)).sum_add_tsum_nat_add N
  rw [← sum_range_add_sum_Ico _ hk] at hd
  rw [value,mul_comm (1-q),mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,← hd]
  refine add_le_add (add_le_add_left ?_ _) ?_
  · have hh (n : ℕ) : hit S n * q^n ≤ 1 := (mul_le_of_le_one_left
      (pow_nonneg hn _) (bit_bound _ _)).trans (pow_le_one₀ hn ht.le)
    simpa using sum_le_sum (s := range K) fun n _ => hh n
  · have h₁ : ∀ i : ℕ, hit S (i+N) * q^(i+N) ≤ q^i * q^N := by
      intro i
      rw [← pow_add]
      exact mul_le_of_le_one_left (pow_nonneg hn _) (bit_bound _ _)
    have h₂ := (summable_geometric_of_lt_one hn ht).mul_right (q^N)
    have h₃ := Summable.of_nonneg_of_le
      (fun i => mul_nonneg (hit_nn _ (i+N)) (pow_nonneg hn _)) h₁ h₂
    apply (h₃.tsum_le_tsum h₁ h₂).trans
    rw [tsum_mul_right,tsum_geometric_of_lt_one hn ht]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hn _)
    have hw : cut N ≤ 1-q := le_sub_comm.mpr hq.2
    exact (one_div (1-q)).symm.le.trans ((one_div_le_one_div_of_le (cut_pos N) hw).trans_eq
      (by rw [cut,one_div,one_div,inv_inv]))

end Erdos749.Abel
