import Erdos749.NarrowsComplete

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Asymptotics FiniteTest

/-- The order gain over Shoal is unbounded, independent of all constants. -/
theorem beats_shoal : squared =o[atTop] Shoal.swift := by
  rw [isLittleO_iff]
  intro c hc
  have hh : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop (1/c)),eventually_ge_atTop (exp 2)]
    with x hx hd
  have hp := squared_nonneg hd
  have he : 1 ≤ c * log (log x) := by
    rw [mul_comm];exact (div_le_iff₀ hc).mp hx
  have hm := mul_le_mul_of_nonneg_right he hp
  rw [one_mul] at hm
  rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg
    (Shoal.swift_nonneg hd)]
  apply hm.trans_eq
  unfold squared Shoal.swift
  ring

theorem beats_shoal_log :
    (fun t : ℕ => squared (log t)) =o[atTop] (fun t : ℕ => Shoal.swift (log t)) :=
  beats_shoal.comp_tendsto (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem beats_keel : squared =o[atTop] refined :=
  beats_shoal.trans Shoal.gain

theorem beats_keel_log :
    (fun t : ℕ => squared (log t)) =o[atTop] (fun t : ℕ => refined (log t)) :=
  beats_shoal_log.trans Shoal.gain_log

/-- Transfer the new finite cap back to recurrent full windows on a
single globally bounded representation set. -/
theorem durable :
    ∃ (B : ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ u : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∃ A : Set ℕ,
        (∀ t, sumRep A t ≤ B*(⌈K*squared (log (↑(2*u : ℕ)))⌉₊+2^r)) ∧
        Grove.Returns A r u ∧ (u:ℝ)/(u+3) ≤ (A+A).upperDensity ∧
        ∀ᶠ N in atTop, N^(2^r-3) ≤ (box A N).card^(2*2^r) := by
  obtain ⟨B,_,hB⟩ := Grove.recall
  obtain ⟨K,hK,hs⟩ := table
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  refine ⟨B,K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (m+61)] with u hu
  intro r hr
  obtain ⟨A,hc,hp,_,hd⟩ := hB (Nat.succ_pos u) hr (hm (2*u) (by omega) (u+1))
  have hh := Grove.returned (fun a ha => (hp a ha).2 (Nat.lt_succ_self _)) hr
  exact ⟨A,hc,hh,hd (Nat.lt_succ_self _),hh.size (by omega)⟩

end Erdos749.Narrows
