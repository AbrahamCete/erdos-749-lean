import Erdos749.MarkedRun

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! The marked three-hit obstruction at ordered cap nine is at least
logarithmic squared. The conclusion is about product-marginal local
models; no such hypothesis is automatic for deterministic sets. -/

variable {a : Coin} {H : Seq} {K P : ℝ} {d : ℕ}

lemma Spec.horizons (s : Spec a H K) (h : Spaced K P d) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^2 ≤ (1+4*price P)*budget H (horizon d m) := by
  filter_upwards [eventually_gt_atTop 0,power_wins (P^8) 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*fixed P))]
    with m hm hl ha
  have hh : 0 ≤ budget H (horizon d m) := sum_nonneg fun _ _ => s.pos _
  by_cases hc : budget H (horizon d m) ≤ (m:ℝ)^2
  · have u : Run a H K P d m := ⟨s,h,hm,hl,hc⟩
    linarith only [u.charge,hh,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) m)]
  · exact (le_of_not_ge hc).trans (le_mul_of_one_le_left hh
      (le_add_of_nonneg_right (by unfold price; positivity)))

lemma Spec.logs (s : Spec a H K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (log N)^2 ≤ C*budget H N := by
  obtain ⟨d,P,h⟩ := spacing s.size
  let b : ℕ := 2^(16*d)
  have hb : 1 < b := one_lt_pow₀ (by decide) (by have := h.pos; omega)
  have hl : 0 < log b := log_pos (by exact_mod_cast hb)
  have ht : Tendsto (Nat.log b) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (b^k)] with N hN using Nat.le_log_of_pow_le hb hN
  have hp : 0 ≤ price P := by unfold price; positivity
  refine ⟨(2*log b)^2*(1+4*price P),by positivity,?_⟩
  filter_upwards [ht.eventually (s.horizons h),ht.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N hH hm hN
  let m := Nat.log b N
  have hx : horizon d m ≤ N := by
    rw [horizon,pow_mul]
    exact Nat.pow_log_le_self b hN.ne'
  have hu : log N ≤ 2*log b*m := by
    have hu' : (N:ℝ) ≤ (b:ℝ)^(m+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self hb N).le
    have he := log_le_log (by positivity) hu'
    rw [log_pow,Nat.cast_succ] at he
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [he,mul_le_mul_of_nonneg_right hm' hl.le]
  refine (pow_le_pow_left₀ (log_natCast_nonneg _) hu 2).trans ?_
  rw [mul_pow (2*log b),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_left
    (budget_mono s.pos hx) (by positivity))) (sq_nonneg _)

lemma pad_budget (H : Seq) (B N : ℕ) :
    budget (fun n => H n + if n < B then ((B:ℝ)+10)^2 else 0) N ≤
      budget H N + B*((B:ℝ)+10)^2 := by
  rw [budget,budget,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((range N).filter (· < B)).card ≤ B := by
    have hs : (range N).filter (· < B) ⊆ range B :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card hs).trans_eq (card_range _)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)) _

theorem log_holes (ha : Tendsto a.p atTop (𝓝 0)) (hH : ∀ n, 0 ≤ H n)
    (h : ∀ᶠ n in atTop, ∃ w, Law a 4 n w ∧ w ∅ ≤ H n + midProb a n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*(log N)^2 ≤ ∑ n ∈ range N, H n := by
  obtain ⟨B,hB⟩ := padded hH ((small_late ha).and h)
  obtain ⟨C,hC,hc⟩ := hB.logs
  have ht := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨(2*C)⁻¹,by positivity,?_⟩
  filter_upwards [hc,ht.eventually (eventually_ge_atTop (2*C*(B*((B:ℝ)+10)^2)))]
    with N hn hl
  change 2*C*(B*((B:ℝ)+10)^2) ≤ (log N)^2 at hl
  rw [inv_mul_le_iff₀ (by positivity)]
  change _ ≤ 2*C*budget H N
  linarith only [hn,hl,mul_le_mul_of_nonneg_left (pad_budget H B N) hC.le]

end Erdos749.Moment.Marked
