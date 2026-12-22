import Erdos749.GroveAlarm

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! The surplus allowance can hold just cofinally. Even the truncation
height may be chosen after seeing the horizon, and intermediate prefixes
below a moving floor need not be controlled. -/

variable {A : Set ℕ}

lemma zero_excess (h : ∀ t, sumRep A t ≤ C) (N : ℕ) : excess A C N = 0 :=
  sum_eq_zero fun t _ => Nat.sub_eq_zero_of_le (h t)

/-- This relaxes a worst-case cap to an aggregate square-root budget on
the surplus alone, at cofinally many horizons of every slow rate. -/
theorem tolerance_iff : erdos_749 ↔
    ∀ G, Rate G → ∀ k : ℕ, 2 ≤ k → ∃ (A : Set ℕ) (D : ℕ),
      1-1/(k:ℝ) ≤ (A+A).lowerDensity ∧ ∃ᶠ N in atTop,
        ∃ C ≤ D*(G N+1), ∀ M, G N^2/4 ≤ M → 2*M ≤ N →
          k*(C+1)*excess A C (2*M)^2 ≤ M := by
  constructor
  · intro h G _ k hk
    have hk' : 0 < k := by omega
    obtain ⟨A,hd,hc⟩ := h (1/k) (by positivity)
    obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hc
    refine ⟨A,C,hd,(Eventually.of_forall fun N => ?_).frequently⟩
    exact ⟨C,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),
      fun M _ _ => by simp [zero_excess hC]⟩
  intro h
  by_contra hn
  obtain ⟨k,hk,hg⟩ := divergent_iff.mp hn
  have hr := rate hk hg
  let l := 32*k^2+2
  obtain ⟨A,D,hd,hh⟩ := h _ hr l (by unfold l; omega)
  have he : 1-1/((2*k:ℕ):ℝ) < (A+A).lowerDensity := by
    refine lt_of_lt_of_le (sub_lt_sub_left ?_ _) hd
    apply one_div_lt_one_div_of_lt
    · have hp : 0 < 2*k := by omega
      positivity
    exact_mod_cast (show 2*k < l by unfold l; nlinarith)
  obtain ⟨N,⟨C,hC,hM⟩,hN⟩ := (hh.and_eventually (alarm hk hr he D)).exists
  obtain ⟨M,hl,hu,hm⟩ := hN C hC
  exact hm.not_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show 32*k^2 ≤ l by unfold l; omega))).trans (hM M hl hu))

/-- The same allowance with a single truncation level and no rate
quantifier suffices. -/
theorem excess_iff : erdos_749 ↔ ∀ k : ℕ, 2 ≤ k → ∃ (A : Set ℕ) (C : ℕ),
    1-1/(k:ℝ) ≤ (A+A).lowerDensity ∧
    ∀ᶠ M in atTop, k*(C+1)*excess A C (2*M)^2 ≤ M := by
  constructor
  · intro h k hk
    have hk' : 0 < k := by omega
    obtain ⟨A,hd,hc⟩ := h (1/k) (by positivity)
    obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hc
    exact ⟨A,C,hd,Eventually.of_forall fun M => by simp [zero_excess hC]⟩
  intro h
  apply tolerance_iff.mpr
  intro G hG k hk
  obtain ⟨A,C,hd,hc⟩ := h k hk
  obtain ⟨m,hm⟩ := eventually_atTop.mp hc
  refine ⟨A,C,hd,Eventually.frequently ?_⟩
  filter_upwards [hG.grows.eventually (eventually_ge_atTop (4*m))] with N hN
  refine ⟨C,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),?_⟩
  intro M hl _
  apply hm
  change 4*m ≤ G N at hN
  have : 4*m ≤ (G N)^2 := by nlinarith
  omega

/-- If the lower-density question has a negative answer, the *same*
forcing schedule still admits an upper-density-one counterexample,
with frequent long full runs and near-root growth at every cutoff. -/
theorem separation (hn : ¬ erdos_749) :
    ∃ k ≥ 2, Rate (pace k) ∧
      (∀ B : Set ℕ, 1-1/((2*k:ℕ):ℝ) < (B+B).lowerDensity → ∀ D : ℕ,
        ∀ᶠ N in atTop, ∀ C ≤ D*(pace k N+1),
        ∃ M, late k N ≤ M ∧ 2*M ≤ N ∧ M < 32*k^2*(C+1)*excess B C (2*M)^2) ∧
      ∃ A : Set ℕ, (∀ t, sumRep A t ≤ pace k t) ∧
        (A+A).upperDensity = 1 ∧ (A+A).lowerDensity = 0 ∧
        (∀ d : ℕ, ∀ᶠ N in atTop, N^d ≤ (box A N).card^(2*d+1)) ∧ ∀ r u, Returns A r u := by
  obtain ⟨k,hk,hg⟩ := divergent_iff.mp hn
  have hr := rate hk hg
  obtain ⟨A,_,hc,hu,hl,hs,hh,_⟩ := slow hr.grows
  exact ⟨k,hk,hr,fun _ hd => alarm hk hr hd,A,hc,hu,hl,hs,hh⟩

end Erdos749.Grove
