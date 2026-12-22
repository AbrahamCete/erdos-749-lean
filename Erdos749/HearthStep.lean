import Erdos749.HearthShell

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
variable {V₀ : ℕ → Finset ℕ}

def quota (S : Set ℕ) (U : ℕ) := 2*((box S (2*U)).card+1)

structure Ready (S : Set ℕ) (V₀ : ℕ → Finset ℕ) (M U z d : ℕ) : Prop where
  reserves : (box S (2*U)).card*z ≤ U
  choices : ∀ t ∈ S, M ≤ t → t < U →
    (∀ x ∈ V₀ t, x ≤ t) ∧ 32*z*(quota S U)^2 ≤ (V₀ t).card ∧
      128*(quota S U)*U ≤ (V₀ t).card*z^d

structure Stage (F : Finset ℕ) (S : Set ℕ) (V₀ : ℕ → Finset ℕ) (H M z d : ℕ) : Prop where
  span : F ⊆ range M
  size : F.card ≤ 2*(box S M).card+1
  work : ∀ t ∈ box S M, Holds (↑F) V₀ t
  safe : ∀ u ≥ H, score F (queue S M) u ≤ d
  cost : gauge F S H M z ≤ 32*M

lemma tally (S : Set ℕ) (h : M ≤ U) :
    (box S M).card + ((box S U) \ (box S M)).card = (box S U).card := by
  rw [add_comm]
  exact card_sdiff_add_card_eq_card (fun _ hx => mem_box.mpr
    ⟨(mem_box.mp hx).1.trans_le h,(mem_box.mp hx).2⟩)

theorem Stage.step (h : Stage F S V₀ H M z d) (hd : 1 ≤ d) (hz : 1 ≤ z)
    (hU : U = (4^d*2)*M)
    (hr : Ready S V₀ M U (2*z) d) :
    ∃ G : Finset ℕ, F ⊆ G ∧ Stage G S V₀ H U (2*z) d := by
  have hm : M ≤ U := by rw [hU]; exact Nat.le_mul_of_pos_left _ (by positivity)
  let X := box S U \ box S M
  have hi {t : ℕ} : t ∈ X ↔ t ∈ queue S M ∧ t < U := by
    constructor
    · intro ht
      obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨ha,hb⟩ := mem_box.mp hl
      exact ⟨⟨hb,not_lt.mp fun he => hh (mem_box.mpr ⟨he,hb⟩)⟩,ha⟩
    · rintro ⟨⟨hs,hm⟩,ht⟩
      exact Finset.mem_sdiff.mpr ⟨mem_box.mpr ⟨ht,hs⟩,fun h => hm.not_gt (mem_box.mp h).1⟩
  have he : queue S M \ (↑X : Set ℕ) = queue S U := by
    ext t
    simp only [Set.mem_sdiff,Finset.mem_coe,hi,queue,Set.mem_ofPred_eq]
    grind
  have hs : (box S M).card + X.card = (box S U).card := tally S hm
  have hu : (box S U).card ≤ (box S (2*U)).card := by
    refine card_le_card fun t ht => mem_box.mpr ⟨?_,(mem_box.mp ht).2⟩
    have := (mem_box.mp ht).1; omega
  have hk : F.card+2*X.card+1 ≤ quota S U := by
    unfold quota; have := h.size; omega
  have hc := rise h.span h.safe h.cost hU hr.reserves
  obtain ⟨G,hFG,hG,hg,hx,hc',hp'⟩ := batch (by omega : 1 ≤ 2*z) (Ico H (2*U))
    (fun u hu => h.safe u (mem_Ico.mp hu).1) hc
    (fun _ t => hi.mp t)
    (fun t ht => hr.choices t (hi.mp ht).1.1 (hi.mp ht).1.2 (hi.mp ht).2) hk
    (h.span.trans (range_mono hm))
  refine ⟨G,hFG,hG,by have := h.size; omega,?_,?_,?_⟩
  · intro t ht
    by_cases h₁ : t ∈ box S M
    · exact (h.work t h₁).mono hFG
    · exact hx t (mem_sdiff.mpr ⟨ht,h₁⟩)
  · rw [he] at hc'
    intro u hu
    by_cases hlt : u < 2*U
    · exact hc' u (mem_Ico.mpr ⟨hu,hlt⟩)
    · unfold score
      rw [unlit hG (le_of_not_gt hlt)]
      split <;> omega
  · rw [he] at hp'
    have hk' : 0 < 2*quota S U := by omega
    apply Nat.le_of_mul_le_mul_left _ hk'
    apply hp'.trans
    apply (Nat.mul_le_mul (show 2*quota S U+X.card ≤ 3*quota S U by omega) hc).trans
    nlinarith

end Erdos749.Hearth
