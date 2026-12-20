import Erdos749.ShearSequence

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! The retained construction has counting exponent √6−2 with
a subexponential loss exp(−O(√log X)), uniformly in the cutoff X. -/

open Filter AdditiveCombinatorics
variable {N k : ℕ}

lemma base_gt (k : ℕ) : k < base k := by
  apply lt_of_le_of_lt (by omega : k ≤ k^2 + 4*k)
  exact Nat.lt_two_pow_self

lemma bracket (h : base 256 ≤ N) : ∃ k ≥ 256, base k ≤ N ∧ N < base (k+1) := by
  let P (j : ℕ) := base j ≤ N
  let k := Nat.findGreatest P (N+1)
  have hn : 256 ≤ N+1 := ((base_gt 256).le.trans h).trans (by omega)
  have hk : P k := Nat.findGreatest_spec hn h
  have ht : 256 ≤ k := Nat.le_findGreatest hn h
  have hl : k < N := (base_gt k).trans_le hk
  have hh : ¬P (k+1) := Nat.findGreatest_is_greatest (P := P) (n := N+1)
    (Nat.lt_succ_self k) (by omega)
  exact ⟨k,ht,hk,lt_of_not_ge hh⟩

lemma log_base (k) : log (base k) = ((k:ℝ)^2 + 4*k) * log 2 := by
  simp [base,Real.log_pow]

lemma log_keep (hk : 256 ≤ k) :
    (γ*(k:ℝ)^2-50*k)*log 2 ≤ log (keep k) := by
  have hh := bits_large hk
  unfold keep
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat,Nat.cast_sub (by omega : 9*k ≤ bits k)]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  have he := Nat.lt_floor_add_one (γ*(k:ℝ)^2)
  rw [← hh.2] at he
  push_cast at he
  linarith [show (256:ℝ) ≤ k by exact_mod_cast hk]

lemma log_growth (hk : 256 ≤ k) (hn : base k ≤ N) (hu : N < base (k+1)) :
    log N * γ - 60 * √(log N) ≤ log (keep k) := by
  have hp := (base_pos k).trans_le hn
  have h₁ := Real.log_le_log (by exact_mod_cast base_pos k : (0:ℝ) < base k)
    (by exact_mod_cast hn : (base k:ℝ) ≤ N)
  have h₂ := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < N)
    (by exact_mod_cast hu.le : (N:ℝ) ≤ base (k+1))
  rw [log_base] at h₁ h₂
  push_cast at h₂
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (k:ℝ)*log 2 ≤ √(log N) := by
    rw [Real.le_sqrt (by positivity) (Real.log_natCast_nonneg _)]
    linarith only [h₁, mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (k:ℝ)^2 * log 2), show 0 ≤ (k:ℝ)*log 2 by positivity]
  have hx : (((k:ℝ)+1)^2+4*(k+1))*γ ≤ γ*(k:ℝ)^2 + 10*k := by
    have := (show (256:ℝ) ≤ k by exact_mod_cast hk)
    nlinarith [gamma_bounds.2]
  apply le_trans _ (log_keep hk)
  linarith only [mul_le_mul_of_nonneg_right h₂ gamma_pos.le,
    mul_le_mul_of_nonneg_right hx hlog.le,he]

lemma shell_infinite {A : Set ℕ} (h : ∀ k ≥ 256, ∀ N ≥ base k, keep k ≤ (box A N).card) :
    A.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let k := n+256
  have hk : 256 ≤ k := by unfold k; omega
  by_contra! hh
  have he : box A (base k) ⊆ range (n+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_iff.mpr (hh i (mem_box.mp hi).2))
  have hb := card_le_card he
  rw [card_range] at hb
  have hl : k < keep k := by
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := bits k-9*k))
    have := (bits_large hk).1
    omega
  have ht := h k hk (base k) le_rfl
  unfold k at *
  omega

/-- A single infinite set, ordered cap four at every target. -/
theorem root_six :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 4) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ) ^ (√6-2:ℝ) * exp (-60 * √(log N)) ≤ ((box A N).card : ℝ) := by
  obtain ⟨A,hc,h⟩ := shell_theorem
  refine ⟨A,shell_infinite h,hc,?_⟩
  filter_upwards [eventually_ge_atTop (base 256)] with N hN
  obtain ⟨k,hk,hn,hu⟩ := bracket hN
  have hp := (base_pos k).trans_le hn
  have he := log_growth hk hn hu
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp : (0:ℝ) < N),← exp_add]
  apply le_trans _ (show (keep k:ℝ) ≤ (box A N).card from by exact_mod_cast h k hk N hn)
  have hx : (0:ℝ) < keep k := by unfold keep; positivity
  apply le_trans _ (le_of_eq (exp_log hx))
  rw [exp_le_exp,neg_mul,← sub_eq_add_neg]
  exact he

end Erdos749.Shear
