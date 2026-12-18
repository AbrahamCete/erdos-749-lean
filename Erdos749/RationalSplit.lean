import Erdos749.SlopeDiscard

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

/-!
Rational labels do not change the translate argument: two points with
a common base label differ by an integer difference of their shifts.
-/

def charge (F : Finset ℕ) (z : ℚ × ℚ) := extra F (0,⌊z.2-z.1⌋₊)

lemma pair_charge {T : Finset ℚ} {x y : ℕ} {a s t : ℚ}
    (hs : s ∈ T) (ht : t ∈ T) (hx : x ∈ F) (hy : y ∈ F)
    (hx' : (x:ℚ) = a+s) (hy' : (y:ℚ) = a+t) (h : x < y) :
    x ∈ (T ×ˢ T).biUnion (charge F) := by
  refine mem_biUnion.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,?_⟩
  have he : t-s = (↑(y-x):ℚ) := by rw [Nat.cast_sub h.le,hx',hy']; ring
  have hh : 0 < y-x := by omega
  simp only [charge,extra,he,Nat.floor_natCast,hh,ite_true,Nat.sub_zero,mem_union,
    links,mem_filter,hx,Nat.add_sub_of_le h.le,hy,true_and]
  omega

lemma residual_injection {S T : Finset ℚ}
    (h : ∀ x ∈ F, ∃ a ∈ S, ∃ t ∈ T, (x:ℚ) = a+t) :
    (F \ (T ×ˢ T).biUnion (charge F)).card ≤ S.card := by
  choose! f hf g hg e using h
  refine card_le_card_of_injOn f (fun x hx => hf x (mem_sdiff.mp hx).1) ?_
  intro x hx y hy hu
  obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
  have h₁ := e x hx₁
  have h₂ := e y hy₁
  rw [← hu] at h₂
  rcases lt_trichotomy x y with hh|hh|hh
  · exact False.elim (hx₂ (pair_charge (hg x hx₁) (hg y hy₁) hx₁ hy₁ h₁ h₂ hh))
  · exact hh
  · exact False.elim (hy₂ (pair_charge (hg y hy₁) (hg x hx₁) hy₁ hx₁ h₂ h₁ hh))

lemma rational_split {S T : Finset ℚ}
    (h : ∀ x ∈ F, ∃ a ∈ S, ∃ t ∈ T, (x:ℚ) = a+t)
    (hc : Cap F (k+1)) (hB : ∀ G ⊆ F, Cap G k → G.card ≤ b) :
    F.card ≤ S.card + 2*T.card^2*b := by
  let J := (T ×ˢ T).biUnion (charge F)
  have hu := card_biUnion_le_card_mul (T ×ˢ T) (charge F) (2*b)
    (fun z _ => extra_small hc hB _)
  rw [card_product,← sq,mul_left_comm,← mul_assoc] at hu
  rw [← card_sdiff_add_card_inter F J]
  exact Nat.add_le_add (residual_injection h) ((card_le_card inter_subset_right).trans hu)

lemma rational_budget {S T : Finset ℚ} {J : Finset ℕ}
    (h : ∀ x ∈ F, x ∈ J ∨ ∃ a ∈ S, ∃ t ∈ T, (x:ℚ) = a+t)
    (hc : Cap F (k+1)) (hB : ∀ G ⊆ F, Cap G k → (G.card:ℝ) ≤ E) (he : 0 ≤ E) :
    (F.card:ℝ) ≤ S.card+2*(T.card:ℝ)^2*E+J.card := by
  have hh (x) (hx : x ∈ F \ J) := (h x (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
  have ht := rational_split hh
    (fun n => (ways_mono sdiff_subset sdiff_subset n).trans_lt (hc n))
    (fun G hg hg' => Nat.le_floor (hB G (hg.trans sdiff_subset) hg'))
  have hu : F.card ≤ S.card+2*T.card^2*⌊E⌋₊+J.card := by
    rw [← card_sdiff_add_card_inter F J]
    exact Nat.add_le_add ht (card_le_card inter_subset_right)
  have he' : (F.card:ℝ) ≤ S.card+2*(T.card:ℝ)^2*⌊E⌋₊+J.card := by exact_mod_cast hu
  exact he'.trans (by gcongr; exact Nat.floor_le he)

end Erdos749.Affine
