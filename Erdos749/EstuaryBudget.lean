import Erdos749.EstuaryShared

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {S : Set ℕ} {T : Collection} {D ε : ℝ} {G G' : ℕ → ℕ}

def amplitude (ε : ℝ) := ⌊√(log (2/ε))⌋₊+1

lemma amplitude_le (ε : ℝ) : (amplitude ε:ℝ) ≤ √(log (2/ε))+1 := by
  rw [amplitude,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (sqrt_nonneg _)) le_rfl

lemma target (hε : 0 < ε) : 2*shade (amplitude ε) ≤ ε := by
  have hh : √(log (2/ε)) < (amplitude ε:ℝ) := by
    rw [amplitude,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hx : log (2/ε) ≤ (amplitude ε:ℝ)^2 :=
    (le_max_left _ _).trans ((Real.sq_sqrt' (x:=log (2/ε))).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) hh.le 2))
  have hz := Real.exp_le_exp.mpr hx
  rw [exp_log (by positivity),div_le_iff₀ hε] at hz
  rw [shade,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm ε]
  exact hz

/-- All positive tolerances are available with the same two constants.
In particular the overhead for fixed loss is of square-root-log order. -/
theorem fixed :
    ∃ (H : ℕ) (D : ℝ), 0 < H ∧ 0 < D ∧ ∀ ε : ℝ, 0 < ε →
      ∃ U : Set ℕ, 1-ε ≤ (U+U).lowerDensity ∧
        (∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep U t:ℝ) ≤ D*squared (log N)) ∧
        ∀ x : ℕ, preCount U x ≤ (H:ℝ)*(√(log (2/ε))+1)*√x := by
  obtain ⟨S,T,D,H,h⟩ := universal
  refine ⟨H,D,h.cost,h.positive,fun ε he => ⟨T fun _ => amplitude ε,?_,?_,?_⟩⟩
  · exact (sub_le_sub_left (target he) 1).trans
      (h.loss (Nat.succ_pos _) (Eventually.of_forall fun _ => le_rfl))
  · filter_upwards [h.bound] with N hN
    exact fun t ht => (Nat.cast_le.mpr (inherits (h.inside _) t)).trans (hN t ht)
  intro x
  exact (h.size _ x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (amplitude_le ε) (Nat.cast_nonneg H)) (sqrt_nonneg _))

def throttle (H : ℕ) (G : ℕ → ℕ) (n : ℕ) :=
  Nat.findGreatest (fun k => ∀ x ≥ 4^n, H*k ≤ G x) n

lemma throttle_safe (H : ℕ) (G : ℕ → ℕ) (n x : ℕ) (hx : 4^n ≤ x) :
    H*throttle H G n ≤ G x := by
  have h : ∀ x ≥ 4^n, H*0 ≤ G x := by simp
  exact Nat.findGreatest_spec (P:=fun k => ∀ x ≥ 4^n, H*k ≤ G x) (Nat.zero_le n) h x hx

lemma throttle_mono (H : ℕ) : Monotone (throttle H) := by
  intro G G' h n
  exact Nat.le_findGreatest (Nat.findGreatest_le (P:=fun k => ∀ x ≥ 4^n, H*k ≤ G x) n)
    (fun x hx => (throttle_safe H G n x hx).trans (h x))

lemma throttle_above (hg : ∀ᶠ x in atTop, H*k ≤ G x) :
    ∀ᶠ n in atTop, k ≤ throttle H G n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop M] with n hn hm
  have he : n ≤ 4^n := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  exact Nat.le_findGreatest hn (fun x hx => hM x ((hm.trans he).trans hx))

lemma Shared.funded (h : Shared S T D H) (G : ℕ → ℕ) (x : ℕ) :
    preCount (T (throttle H G)) x ≤ G x*√(x:ℝ) :=
  h.price _ _ _ (fun n => throttle_safe H G n x)

lemma Shared.limit (h : Shared S T D H) (hg : Tendsto G atTop atTop) :
    1 ≤ (T (throttle H G) + T (throttle H G)).lowerDensity := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  let k := amplitude (ε/2)
  have hk : 1 ≤ k := Nat.succ_pos _
  have h₁ : 2*shade k ≤ ε/2 := target (by positivity)
  have h₂ := h.loss hk (throttle_above (hg.eventually (eventually_ge_atTop (H*k))))
  linarith

end Erdos749.Estuary
