import Erdos749.SplitSequence

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! The two-clock cap-four theorem. The rate is a fixed root of a
cubic transformation; it is strictly above 0.45715503. -/

open Shear (base base_pos base_gt log_base)
variable {k N : ℕ}

lemma bracket (h : base start ≤ N) : ∃ k ≥ start, base k ≤ N ∧ N < base (k+1) := by
  let P (j : ℕ) := base j ≤ N
  let k := Nat.findGreatest P (N+1)
  have hn : start ≤ N+1 := ((base_gt start).le.trans h).trans (by omega)
  have hk : P k := Nat.findGreatest_spec hn h
  have ht : start ≤ k := Nat.le_findGreatest hn h
  have hl : k < N := (base_gt k).trans_le hk
  have hh : ¬P (k+1) := Nat.findGreatest_is_greatest (P := P) (n := N+1)
    (Nat.lt_succ_self k) (by omega)
  exact ⟨k,ht,hk,lt_of_not_ge hh⟩

lemma log_keep (hk : start ≤ k) :
    (c*(k:ℝ)^2-144*k)*log 2 ≤ log (keep k) := by
  have he : 15*k ≤ budget k := by
    have := (primary.large hk).1
    unfold budget
    omega
  rw [keep,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_sub he,budget,c]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith only [primary.lower hk,aux.lower hk,late hk]

lemma log_growth (hk : start ≤ k) (hn : base k ≤ N) (hu : N < base (k+1)) :
    log N*c-154*√(log N) ≤ log (keep k) := by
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
  have hx : (((k:ℝ)+1)^2+4*(k+1))*c ≤ c*(k:ℝ)^2 + 10*k := by
    nlinarith [c_lt,late hk]
  apply le_trans _ (log_keep hk)
  linarith only [mul_le_mul_of_nonneg_right h₂ (by linarith [c_lower] : 0 ≤ c),
    mul_le_mul_of_nonneg_right hx hlog.le,he]

lemma infinite {A : Set ℕ} (h : ∀ k ≥ start, ∀ N ≥ base k, keep k ≤ (box A N).card) :
    A.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let k := n+start
  have hk : start ≤ k := by unfold k; omega
  by_contra! hh
  have he : box A (base k) ⊆ range (n+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_iff.mpr (hh i (mem_box.mp hi).2))
  have hb := card_le_card he
  rw [card_range] at hb
  have hl : k < keep k := by
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := budget k-15*k))
    have := (primary.large hk).1
    unfold budget
    omega
  have ht := h k hk (base k) le_rfl
  unfold k start at *
  omega

theorem two_clocks :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 4) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ) ^ c * exp (-154 * √(log N)) ≤ ((box A N).card : ℝ) := by
  obtain ⟨A,hc,h⟩ := shells
  refine ⟨A,infinite h,hc,?_⟩
  filter_upwards [eventually_ge_atTop (base start)] with N hN
  obtain ⟨k,hk,hn,hu⟩ := bracket hN
  have hp := (base_pos k).trans_le hn
  have he := log_growth hk hn hu
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp : (0:ℝ) < N),← exp_add]
  apply le_trans _ (show (keep k:ℝ) ≤ (box A N).card from by exact_mod_cast h k hk N hn)
  have hx : (0:ℝ) < keep k := by unfold keep; positivity
  apply le_trans _ (le_of_eq (exp_log hx))
  rw [exp_le_exp,neg_mul,← sub_eq_add_neg]
  exact he

theorem power_growth :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 4) ∧
      ∀ α : ℝ, α < c → ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((box A N).card : ℝ) := by
  obtain ⟨A,hi,hc,hN⟩ := two_clocks
  refine ⟨A,hi,hc,fun α hα => ?_⟩
  have hh := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hN,eventually_gt_atTop 0,
    hh.eventually (eventually_ge_atTop ((154/(c-α))^2))] with N hn hp hl
  apply le_trans _ hn
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp : (0:ℝ) < N),
    Real.rpow_def_of_pos (by exact_mod_cast hp : (0:ℝ) < N),← exp_add,exp_le_exp]
  have hf : 154 ≤ √(log N)*(c-α) := (div_le_iff₀ (sub_pos.mpr hα)).mp
    ((Real.le_sqrt (by positivity : (0:ℝ) ≤ 154/(c-α)) (Real.log_natCast_nonneg _)).mpr hl)
  have he := mul_le_mul_of_nonneg_left hf (sqrt_nonneg (log N))
  rw [← mul_assoc,← sq,sq_sqrt (log_natCast_nonneg _)] at he
  linarith only [he]

theorem cap_four :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 4) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(45715503/100000000:ℝ) ≤ ((box A N).card : ℝ) := by
  obtain ⟨A,hi,hc,hh⟩ := power_growth
  exact ⟨A,hi,hc,hh _ c_lower⟩

end Erdos749.Split
