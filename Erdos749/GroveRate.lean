import Erdos749.GroveExcise

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Under the negation, one normalized rate, not depending on A,
would bound the peaks of every sufficiently dense sumset from below,
past every fixed multiple and throughout every late horizon. -/

variable {G : ℕ → ℕ} {A : Set ℕ}

def pace (k N : ℕ) := (cost k (N/2)).sqrt

structure Rate (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  step : ∀ N, G (N+1) ≤ G N+1
  grows : Tendsto G atTop atTop

lemma pace_sq (k N : ℕ) : pace k N ^ 2 ≤ cost k (N/2) := Nat.sqrt_le' _

theorem rate (hk : 2 ≤ k) (hd : Tendsto (cost k) atTop atTop) : Rate (pace k) := by
  constructor
  · intro n m h
    exact Nat.sqrt_le_sqrt (cost_mono k (Nat.div_le_div_right h))
  · intro N
    have hc := (cost_mono k (by omega : (N+1)/2 ≤ N/2+1)).trans (cost_step hk _)
    unfold pace
    rw [← Nat.lt_succ_iff,Nat.sqrt_lt]
    simp only [Nat.succ_eq_add_one]
    nlinarith only [hc,Nat.sqrt_le_add (cost k (N/2))]
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨n,hn⟩ := (hd.eventually (eventually_ge_atTop (b*b))).exists
  filter_upwards [eventually_ge_atTop (2*n)] with N hN
  exact Nat.le_sqrt.mpr (hn.trans (cost_mono k (by omega : n ≤ N/2)))

lemma pace_large (h : Rate (pace k)) (C : ℕ) :
    ∀ᶠ N in atTop, C * (pace k N + 1) + 2 * pace k N < cost k (N/2) := by
  filter_upwards [h.grows.eventually (eventually_ge_atTop (C+4))] with N hN
  have hh : C+4 ≤ pace k N := hN
  apply lt_of_lt_of_le _ (pace_sq k N)
  nlinarith

theorem force (hk : 2 ≤ k) (h : Rate (pace k)) (hd : 1-1/(k:ℝ) < (A+A).lowerDensity)
    (C : ℕ) : ∀ᶠ N in atTop, C * (pace k N + 1) < peak A N := by
  obtain ⟨T,ht⟩ := majorant (by omega : 0 < k) hd
  filter_upwards [pace_large h C,h.grows.eventually (eventually_ge_atTop T)] with N hN hT
  have he := ht (N/2)
  have hl : peak A (2*(N/2)) ≤ peak A N :=
    peak_le.mpr fun t ht => peak_le.mp le_rfl t (by omega)
  change T ≤ pace k N at hT
  omega

theorem force_often (hk : 2 ≤ k) (h : Rate (pace k))
    (hd : 1-1/(k:ℝ) < (A+A).lowerDensity) (C : ℕ) :
    ∃ᶠ n in atTop, C * (pace k n + 1) < sumRep A n := by
  apply frequently_atTop.mpr
  intro m
  obtain ⟨N,hN⟩ := (force hk h hd (C+peak A m)).exists
  have h' : ¬ ∀ n < N, sumRep A n ≤ (C+peak A m)*(pace k N+1) :=
    fun hc => hN.not_ge (peak_le.mpr hc)
  push Not at h'
  obtain ⟨n,hn,hh⟩ := h'
  refine ⟨n,?_,lt_of_le_of_lt (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (h.mono hn.le) 1)) hh⟩
  by_contra! hlt
  have hs : sumRep A n ≤ peak A m := peak_le.mp le_rfl n hlt
  nlinarith

/-- Enough to beat every unit-step divergent rate cofinally, even
allowing a constant factor depending on both the rate and precision. -/
theorem cofinal_iff : erdos_749 ↔
    ∀ G, Rate G → ∀ ε : ℝ, 0 < ε → ∃ (A : Set ℕ) (C : ℕ),
      1-ε ≤ (A+A).lowerDensity ∧ ∃ᶠ N in atTop, peak A N ≤ C*(G N+1) := by
  constructor
  · intro h G _ ε hε
    obtain ⟨A,hd,hc⟩ := h ε hε
    obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hc
    exact ⟨A,C,hd,(Eventually.of_forall fun _ => peak_le.mpr fun t _ =>
      (hC t).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).frequently⟩
  intro h
  by_contra hn
  obtain ⟨k,hk,hg⟩ := divergent_iff.mp hn
  have hr := rate hk hg
  have hp : (0:ℝ) < 1/k := by
    have : 0 < k := by omega
    positivity
  obtain ⟨A,C,hd,hc⟩ := h _ hr _ (half_pos hp)
  obtain ⟨N,hN,he⟩ := (hc.and_eventually (force hk hr (A:=A) (by linarith) C)).exists
  exact he.not_ge hN

theorem slow_iff : erdos_749 ↔
    ∀ G : ℕ → ℕ, Tendsto G atTop atTop → ∀ ε : ℝ, 0 < ε →
    ∃ A : Set ℕ, 1-ε ≤ (A+A).lowerDensity ∧ ∀ᶠ t in atTop, sumRep A t ≤ G t := by
  constructor
  · intro h G hg ε hε
    obtain ⟨A,hd,hc⟩ := h ε hε
    obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hc
    refine ⟨A,hd,?_⟩
    filter_upwards [hg.eventually (eventually_ge_atTop C)] with t ht
    exact (hC t).trans ht
  intro h
  by_contra hn
  obtain ⟨k,hk,hg⟩ := divergent_iff.mp hn
  have hr := rate hk hg
  have hp : (0:ℝ) < 1/k := by
    have : 0 < k := by omega
    positivity
  obtain ⟨A,hd,hc⟩ := h _ hr.grows _ (half_pos hp)
  obtain ⟨t,ht,he⟩ := ((force_often hk hr (A:=A) (by linarith) 1).and_eventually hc).exists
  omega

end Erdos749.Grove
