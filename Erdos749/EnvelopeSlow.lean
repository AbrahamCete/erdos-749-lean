import Erdos749.EnvelopeSmall

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! No regularity is required of the prescribed superpolynomial
envelope. A monotone minorant uses the minimum over a tail. -/

def floor (φ : ℕ → ℕ) (N : ℕ) := sInf (φ '' Set.Ici N)

lemma floor_le (φ : ℕ → ℕ) (N : ℕ) : floor φ N ≤ φ N :=
  Nat.sInf_le ⟨N,Set.mem_Ici.mpr le_rfl,rfl⟩

lemma floor_ge {a : ℕ} (h : ∀ n ≥ N, a ≤ φ n) : a ≤ floor φ N := by
  refine le_csInf ⟨φ N,⟨N,Set.mem_Ici.mpr le_rfl,rfl⟩⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  exact h _ hn

def slow (φ : ℕ → ℕ) (N : ℕ) := floor φ N/4-2

lemma slow_mono (φ : ℕ → ℕ) : Monotone (slow φ) := by
  intro i j h
  refine Nat.sub_le_sub_right (Nat.div_le_div_right (floor_ge ?_)) _
  intro n hn
  exact Nat.sInf_le ⟨n,Set.mem_Ici.mpr (h.trans hn),rfl⟩

lemma slow_large (ht : Tendsto φ atTop atTop) : Tendsto (slow φ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (4*(a+2)))
  filter_upwards [eventually_ge_atTop j] with N hN
  have hh := floor_ge (φ := φ) (N := N) (fun n hn => hj _ (hN.trans hn))
  unfold slow
  omega

lemma slim (ht : Tendsto φ atTop atTop) : fits (host (slow φ)) φ := by
  filter_upwards [eventually_ge_atTop 2, (slow_large ht).eventually_ge_atTop 1] with N hN h P hp
  refine (bound (slow_mono φ) hN hp).trans (Nat.pow_le_pow_right (by omega) ?_)
  unfold slow at h ⊢
  have := floor_le φ N
  omega

/-- Every genuinely superpolynomial allowance permits a cap-four host
that defeats every positive power at once. There is no cap hypothesis
on a companion beyond its mixed convolution with D. -/
theorem superpolynomial (ht : Tendsto φ atTop atTop) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧ fits D φ ∧
      (∀ k B, compatible D B k → faint B) ∧
      (∀ k, compatible D (words k) (k+1)) := by
  exact ⟨host (slow φ),host_cap _,slim ht,fun _ _ h => uniform (slow_mono φ) (slow_large ht) h,
    words_compatible (host_oriented _)⟩

end Erdos749.Trap.Envelope
