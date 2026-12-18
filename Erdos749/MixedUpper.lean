import Erdos749.MixedFactorial

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Upper bound at the *specified endpoint*. A multiple of a prime square
need not equal this endpoint; overshoot is removed without losing any
representations of elements in the tested prefix.
-/

variable {P p s k A B L K d m h u : ℕ} {D S : Finset ℕ}

lemma clip_holes (S : Finset ℕ) {N M : ℕ} (h : N ≤ M) :
    (holes (S ∩ range N) N).card ≤ (holes S M).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hl,hu⟩ := mem_sdiff.mp hn
  refine mem_sdiff.mpr ⟨range_mono h hl,?_⟩
  intro hh
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_support.mp hh
  have := mem_range.mp hl
  exact hu (mem_support.mpr ⟨a,mem_inter.mpr ⟨ha,mem_range.mpr (by omega)⟩,
    b,mem_inter.mpr ⟨hb,mem_range.mpr (by omega)⟩,rfl⟩)

def volume (K : ℕ) := (2*K)^2

/-- The history need not have any self bound or even a span bound. -/
theorem upper (hp₁ : 4*K ≤ P) (hK : 0 < K) (hk : 256 ≤ k) (hu₀ : 0 < u)
    (hp₂ : P ≤ (k*u)^(68*k)) (hl : (2*A)^2*(2*K)^4 ≤ k)
    (hd : D.card^2*u^2 ≤ 2*A*k*P^2) :
    ∃ S ⊆ range (P^2), (∀ a ∈ S, 2*P^2 ≤ volume K*a) ∧ S.card ≤ 2*volume K*P ∧
      K^2*(holes S (P^2)).card ≤ 23*P^2 ∧
      (∀ n, ways S S n ≤ 64*(1024*k)*volume K) ∧
      (∀ n, ways D S n ≤ 4*(1024*k)*volume K) := by
  obtain ⟨p,hp,h₂,hu,hl'⟩ := scale_prime hp₁ hK
  let _ : Fact p.Prime := ⟨hp⟩
  have hp₀ := hp.pos
  have hp' : p ≤ P := (Nat.le_mul_of_pos_left _ hK).trans hu
  have hq : 0 < p^2 := by positivity
  have hD : (fold D (p^2)).card^4*u^4 ≤ k^3*p^4 := by
    calc
      _ ≤ D.card^4*u^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card_image_le _)
      _ = (D.card^2*u^2)^2 := by ring
      _ ≤ (2*A*k*(2*K*p)^2)^2 := Nat.pow_le_pow_left
        (hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl' _))) _
      _ = (2*A)^2*(2*K)^4*(k^2*p^4) := by ring
      _ ≤ k*(k^2*p^4) := Nat.mul_le_mul_right _ hl
      _ = _ := by ring
  have ht := choose_test hp₀ hD (factorial_tail hk hu₀ (hp'.trans hp₂))
  obtain ⟨G,hG,hc,hr,hm,hs⟩ := graph_selection (fold_range hq) h₂ (by omega)
    (even_iff_two_dvd.mpr (by omega)) ht
  let U := packet G (p^2) (volume K)
  let F := U ∩ range (P^2)
  have he : F ⊆ U := inter_subset_left
  refine ⟨F,inter_subset_right,?_,?_,?_,?_,?_⟩
  · intro a ha
    have hl₀ := (packet_span hq hG hs (he ha)).1
    calc
      _ ≤ 2*(2*K*p)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl' _)
      _ = volume K*(2*p^2) := by unfold volume; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl₀
  · have hb := (card_le_card he).trans (packet_size _ _ _)
    rw [hc] at hb
    exact hb.trans (Nat.mul_le_mul_left _ hp')
  · have hw : P^2 ≤ (volume K+6)*p^2 := by
      refine (Nat.pow_le_pow_left hl' _).trans ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hh := (clip_holes U hw).trans (packet_holes hq hG hs _)
    calc
      _ ≤ K^2*(23*p^2) := Nat.mul_le_mul_left _ hh
      _ = 23*(K*p)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
  · intro n
    exact (ways_mono he he _).trans (packet_self hq hG hs hr _ _)
  · intro n
    exact (ways_mono Subset.rfl he _).trans (unfolded_packet hG hm _ _)

end Erdos749.Mixed
