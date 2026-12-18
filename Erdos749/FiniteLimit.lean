import Erdos749.Threshold
import Erdos749.Packet

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.FiniteTest

/-!
A compactness bridge using one diagonal subsequence of binary words.
No convergence of representation counts is postulated: every single
finite constraint eventually depends on exactly the same bits.
-/

variable {F : Finset ℕ} {A : Set ℕ} {n N : ℕ}

lemma signals (h : ∀ i ≤ n, i ∈ F ↔ i ∈ A) :
    ways F F n = sumRep A n ∧ holes F (n+1) = box (A+A)ᶜ (n+1) := by
  constructor
  · rw [ways,sumRep_eq]
    apply congrArg Finset.card
    ext p
    rw [mem_solutions,mem_fibers]
    by_cases hp : p.1 + p.2 = n
    · simp [hp,h _ (by omega : p.1 ≤ n),h _ (by omega : p.2 ≤ n)]
    · simp [hp]
  · ext i
    simp only [holes,Finset.mem_sdiff,mem_range,mem_box,Set.mem_compl_iff]
    apply and_congr_right
    intro hi
    apply not_congr
    rw [mem_support,Set.mem_add]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,(h _ (by omega)).mp hx,y,(h _ (by omega)).mp hy,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,(h _ (by omega)).mpr hx,y,(h _ (by omega)).mpr hy,rfl⟩

lemma clipped (A : Set ℕ) (hn : n < N) :
    ways (box A N) (box A N) n = sumRep A n ∧
    holes (box A N) (n+1) = box (A+A)ᶜ (n+1) :=
  signals fun i hi => by simp [show i < N by omega]

/-- Every system of local conditions on the current coefficient
and cumulative hole count has a simultaneous realization if each
finite prefix is feasible. -/
theorem realize (R : ℕ → ℕ → ℕ → Prop)
    (h : ∀ N : ℕ, ∃ F : Finset ℕ, ∀ n < N, R n (ways F F n) (holes F (n+1)).card) :
    ∃ A : Set ℕ, ∀ n, R n (sumRep A n) (box (A+A)ᶜ (n+1)).card := by
  choose F hF using h
  let code (j i : ℕ) := decide (i ∈ F j)
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_univ.tendsto_subseq
    (fun j => Set.mem_univ (code j))
  let A := {i : ℕ | x i = true}
  refine ⟨A,?_⟩
  intro n
  have he : ∀ᶠ j in atTop, ∀ i ∈ range (n+1), code (φ j) i = x i := by
    apply (eventually_all_finset _).mpr
    intro i _
    have ht := tendsto_pi_nhds.mp hx i
    rw [nhds_discrete] at ht
    exact tendsto_pure.mp ht
  obtain ⟨j,hj,hj'⟩ := (he.and (eventually_gt_atTop n)).exists
  have hbits : ∀ i ≤ n, i ∈ F (φ j) ↔ i ∈ A := by
    intro i hi
    change i ∈ F (φ j) ↔ x i = true
    rw [← hj i (mem_range.mpr (by omega))]
    simp [code]
  obtain ⟨h₁,h₂⟩ := signals hbits
  rw [← h₁,← h₂]
  exact hF (φ j) n (hj'.trans_le (hφ.id_le j))

end Erdos749.FiniteTest
