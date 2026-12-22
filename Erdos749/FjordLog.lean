import Mathlib.NumberTheory.Harmonic.Bounds
import Erdos749.FjordSparse

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Conventional logarithmic density, with weights 1/t on [1,N]. -/

variable {A : Set ℕ}
open scoped Pointwise

def members (S : Set ℕ) (N : ℕ) := (Icc 1 N).filter (· ∈ S)

lemma mem_members {S : Set ℕ} : t ∈ members S N ↔ t ∈ Icc 1 N ∧ t ∈ S := mem_filter

def mass (S : Set ℕ) (N : ℕ) := ∑ t ∈ members S N, (t:ℝ)⁻¹

def LogFull (S : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ => mass S N / log (N:ℝ)) atTop (𝓝 1)

lemma mass_nonneg (S : Set ℕ) (N : ℕ) : 0 ≤ mass S N :=
  sum_nonneg (fun _ _ => by positivity)

lemma mass_compl (S : Set ℕ) (N : ℕ) :
    mass S N + mass Sᶜ N = (_root_.harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  unfold mass members
  convert sum_filter_add_sum_filter_not (Icc 1 N) (fun t => t ∈ S) (fun t => (t:ℝ)⁻¹) using 3
  congr 1

lemma shell_mass (i : ℕ) : ∑ t ∈ shell i, (t:ℝ)⁻¹ ≤ 4 := by
  calc
    _ ≤ ∑ _ ∈ shell i, ((4:ℝ)^i)⁻¹ := by
      apply sum_le_sum
      intro t ht
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (4:ℝ)^i)
        (by exact_mod_cast (mem_Ico.mp ht).1 : (4:ℝ)^i ≤ t)
    _ ≤ (4:ℝ)^(i+1)*((4:ℝ)^i)⁻¹ := by
      rw [sum_const,nsmul_eq_mul,shell,Nat.card_Ico]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.sub_le (4^(i+1)) (4^i)
    _ = _ := by rw [pow_succ',mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

lemma gap_mass (A : Set ℕ) (hN : N < 4^m) : mass (A+A)ᶜ N ≤ 4*(gaps A m).card := by
  let V := members (A+A)ᶜ N
  have he (t : ℕ) (ht : t ∈ V) : Nat.log 4 t ∈ gaps A m := by
    obtain ⟨ht,hc⟩ := mem_members.mp ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    have hp : t ≠ 0 := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.log_lt_of_lt_pow hp (hu.trans_lt hN)),t,
      log_shell hp,hc⟩
  change (∑ t ∈ V, (t:ℝ)⁻¹) ≤ _
  rw [← sum_fiberwise_of_maps_to he]
  calc
    _ ≤ ∑ _ ∈ gaps A m, (4:ℝ) := by
      apply sum_le_sum
      intro i _
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
        (shell_mass i)
      intro t ht
      obtain ⟨ht',rfl⟩ := mem_filter.mp ht
      obtain ⟨hl,_⟩ := mem_Icc.mp (mem_members.mp ht').1
      exact log_shell (by omega)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

lemma Sparse.small_mass (h : Sparse A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, mass (A+A)ᶜ N < ε*log N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/ε)
  have hk' := (div_lt_iff₀ he).mp hk
  have hg := log_grows (by decide : 1 < 4)
  have hu : Tendsto (fun N => Nat.log 4 N+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) hg
  filter_upwards [hu.eventually (h.null k),eventually_ge_atTop 4] with N hn hN
  let n := Nat.log 4 N
  have hp : 1 ≤ n := Nat.le_log_of_pow_le (by decide) hN
  have hr : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have hl : (n:ℝ) ≤ log N := log4_low (by omega)
  have h₁ : (k:ℝ)*(gaps A (n+1)).card ≤ 2*n := by
    exact_mod_cast (hn.trans (by change n+1 ≤ 2*n; omega))
  apply (gap_mass A (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N)).trans_lt
  change (4:ℝ)*(gaps A (n+1)).card < _
  have hk₀ : (0:ℝ) < k := lt_trans (by positivity) hk
  apply lt_of_mul_lt_mul_left _ hk₀.le
  nlinarith only [h₁,mul_lt_mul_of_pos_right hk' (by linarith : 0 < log N),hl]

lemma Sparse.log_full (h : Sparse A) : LogFull (A+A) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h.small_mass (sub_pos.mpr ha),eventually_ge_atTop 2] with N he hN
    have hp : (1:ℝ) < N := by exact_mod_cast hN
    rw [lt_div_iff₀ (log_pos hp)]
    have hh := log_add_one_le_harmonic N
    have hl := log_le_log (by linarith : (0:ℝ) < N)
      (Nat.cast_le.mpr (Nat.le_succ N) : (N:ℝ) ≤ ↑(N+1 : ℕ))
    linarith only [mass_compl (A+A) N,he,hh,hl]
  intro a ha
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (1/(a-1))),
    eventually_ge_atTop 2] with N he hN
  have hp : (1:ℝ) < N := by exact_mod_cast hN
  rw [div_lt_iff₀ (log_pos hp)]
  have he' := (div_lt_iff₀ (by linarith : 0 < a-1)).mp he
  linarith only [mass_compl (A+A) N, mass_nonneg (A+A)ᶜ N,harmonic_le_one_add_log N,he']

/-- One fixed set: logarithmic density one, an all-prefix subpower of
the logarithm as ordered cap, and all-prefix cardinality exponent 1/2
from below. None of the three quantifiers depends on the power d. -/
theorem logarithmic :
    ∃ A : Set ℕ, LogFull (A+A) ∧ Sparse A ∧
      (∀ d : ℕ, ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep A t : ℝ)^d ≤ log N) ∧
      (∀ d : ℕ, ∀ᶠ N : ℕ in atTop, N^d ≤ (box A N).card^(2*d+1)) := by
  obtain ⟨A,K,hc,hs⟩ := pruned
  exact ⟨A,Sparse.log_full hs,hs,Capped.subpower hc,Sparse.growth hs⟩

end Erdos749.Fjord
