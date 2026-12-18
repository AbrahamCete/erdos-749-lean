import Erdos749.EnvelopeSlow

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! A two-parameter threshold: the cap of the host and the
permitted volume of all its short pairs. -/

def hostile (D : Set ℕ) := ∀ k B, compatible D B k → faint B

lemma incompatible (hf : faint B) (hh : Partner.strong B 1) : False := by
  obtain ⟨C,hC⟩ := hh
  obtain ⟨N,hN,h₁,h₂⟩ := ((eventually_gt_atTop (C^2)).and
    (hC.and (hf 6 (by decide)))).exists
  have he := h₂ 0
  rw [window_zero] at he
  norm_num at h₁
  have hp := Nat.pow_le_pow_left h₁ 2
  rw [mul_pow,← pow_mul] at hp
  have hh' : N^2 ≤ C^2*N := hp.trans (Nat.mul_le_mul_left _ he)
  exact hh'.not_gt (by rw [sq N]; exact Nat.mul_lt_mul_of_pos_right hN (by omega))

lemma forbidden (hh : hostile D) (hc : ∀ n, sumRep D n ≤ c) (hd : Partner.economy D p d) :
    False := by
  obtain ⟨B,_,_,hm,he⟩ := Partner.polynomial (by decide : 0 < 1) hc hd
  exact incompatible (hh _ B hm) he

lemma at_least_four (hh : hostile D) (hc : ∀ n, sumRep D n ≤ c) : 4 ≤ c := by
  by_contra! h
  exact forbidden hh hc (Partner.low (fun n => (hc n).trans (by omega)))

lemma of_bounded (hf : fits D φ) (hb : ∀ N, φ N ≤ p) : ∃ d, Partner.economy D p d := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hf
  let L := M+1
  have hl : 0 < L := Nat.succ_pos _
  refine ⟨L^p,?_⟩
  intro N P hp
  by_cases hn : N = 0
  · have hh : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨_,_,_,ha,hb⟩ := hp _ hv
      omega
    simp [hh]
  by_cases ht : L ≤ N
  · refine (hM N (by omega) P hp).trans ?_
    exact (Nat.pow_le_pow_right (by omega : 0 < N) ((hb N).trans (Nat.le_succ p))).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  · have hs : P.card ≤ L^(φ L) := by
      refine hM L (by unfold L; omega) P ?_
      intro v hv
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp _ hv
      exact ⟨h₁,h₂,h₃,by omega,by omega⟩
    exact hs.trans ((Nat.pow_le_pow_right hl (hb L)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

lemma necessary (hm : Monotone φ) (hf : fits D φ) (hh : hostile D)
    (hc : ∀ n, sumRep D n ≤ c) : Tendsto φ atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  by_cases h : ∃ j, a ≤ φ j
  · obtain ⟨j,hj⟩ := h
    exact (eventually_ge_atTop j).mono (fun _ hn => hj.trans (hm hn))
  · push Not at h
    obtain ⟨_,hd⟩ := of_bounded hf (fun n => (h n).le)
    exact (forbidden hh hc hd).elim

theorem threshold (c : ℕ) (hm : Monotone φ) :
    (∃ D : Set ℕ, (∀ n, sumRep D n ≤ c) ∧ fits D φ ∧ hostile D) ↔
      4 ≤ c ∧ Tendsto φ atTop atTop := by
  constructor
  · rintro ⟨D,hc,hf,hh⟩
    exact ⟨at_least_four hh hc,necessary hm hf hh hc⟩
  · rintro ⟨hc,ht⟩
    obtain ⟨D,hd,hf,hh,_⟩ := superpolynomial ht
    exact ⟨D,fun n => (hd n).trans hc,hf,hh⟩

end Erdos749.Trap.Envelope
