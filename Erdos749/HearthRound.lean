import Erdos749.HearthVeto

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
/-! Batch the changes using linear slack in the number of placements.
The ambient horizon and the weight base stay fixed only within a batch. -/

variable {V₀ : ℕ → Finset ℕ}

def Holds (A : Set ℕ) (V₀ : ℕ → Finset ℕ) (t : ℕ) :=
  ∃ x ∈ V₀ t, x ≤ t ∧ x ∈ A ∧ t-x ∈ A

lemma Holds.mono {A' : Set ℕ} (h : Holds A V₀ t) (ha : A ⊆ A') :
    Holds A' V₀ t := by
  obtain ⟨x,hx,ht,h₁,h₂⟩ := h
  exact ⟨x,hx,ht,ha h₁,ha h₂⟩

lemma advance {p q r : ℕ} (hk : k ≤ K) (hp : 2*K*p ≤ (2*K+k)*r)
    (hq : 4*K*q ≤ (4*K+1)*p) :
    2*K*q ≤ (2*K+(k+1))*r := by
  have ha : p ≤ 2*r ∨ K = 0 := by
    by_cases h : K = 0
    · exact .inr h
    · left
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*K)
      nlinarith [Nat.mul_le_mul_right r hk]
  rcases ha with ha|rfl <;> nlinarith

theorem batch (hz : 1 ≤ z) (W : Finset ℕ) (hc : ∀ u ∈ W, score F R u ≤ d)
    (hp : pot W z F R ≤ 19*U) (hG : ∀ t ∈ G, t ∈ R ∧ t < U)
    (hV : ∀ t ∈ G, (∀ x ∈ V₀ t, x ≤ t) ∧ 32*z*K^2 ≤ (V₀ t).card ∧
          128*K*U ≤ (V₀ t).card*z^d)
    (hK : F.card+2*G.card+1 ≤ K) (hF : F ⊆ range U) :
    ∃ F' : Finset ℕ, F ⊆ F' ∧ F' ⊆ range U ∧ F'.card ≤ F.card+2*G.card ∧
      (∀ t ∈ G, Holds (↑F') V₀ t) ∧
      (∀ u ∈ W, score F' (R \ (↑G : Set ℕ)) u ≤ d) ∧
      2*K * pot W z F' (R \ (↑G : Set ℕ)) ≤ (2*K+G.card) * pot W z F R := by
  induction G using Finset.induction_on with
  | empty => exact ⟨F,by simp [hF]; exact hc⟩
  | @insert t G ht ih =>
    rw [card_insert_of_notMem ht] at hK ⊢
    obtain ⟨H,hFH,hHU,hH,hv,hw,hl⟩ := ih
      (fun a ha => hG a (mem_insert_of_mem ha)) (fun a ha => hV a (mem_insert_of_mem ha))
      (by omega)
    obtain ⟨hr,hu⟩ := hG t (mem_insert_self ..)
    obtain ⟨hs,hc,hr'⟩ := hV t (mem_insert_self ..)
    have hR : t ∈ R \ (↑G : Set ℕ) := ⟨hr,ht⟩
    have hw' : pot W z H (R \ (↑G : Set ℕ)) ≤ 32*U := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*K)
      apply hl.trans
      apply (Nat.mul_le_mul (show 2*K+G.card ≤ 3*K by omega) hp).trans
      nlinarith
    obtain ⟨x,hx,hsafe,hm⟩ := safe_step hR hz hs (by omega : H.card+1 ≤ K) hc hr' hw hw'
    have hxt := hs x hx
    have hI : H ⊆ plant H t x :=
      (subset_insert x H).trans (subset_insert _ _)
    refine ⟨plant H t x,hFH.trans hI,?_,?_,?_,?_⟩
    · exact insert_subset (mem_range.mpr (by omega))
        (insert_subset (mem_range.mpr (by omega)) hHU)
    · have := card_insert_le x H
      have := card_insert_le (t-x) (insert x H)
      unfold plant; omega
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨x,hx,hxt,mem_insert_of_mem (mem_insert_self ..),mem_insert_self ..⟩
      · exact (hv a ha).mono hI
    · have he : R \ (↑(insert t G) : Set ℕ) = (R \ (↑G : Set ℕ)) \ {t} := by
        ext u; simp; tauto
      rw [he]
      exact ⟨hsafe,advance (by omega) hl hm⟩

end Erdos749.Hearth
