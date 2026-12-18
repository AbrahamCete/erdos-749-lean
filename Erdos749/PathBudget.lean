import Erdos749.AffineInnovation

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

/-!
A long window for growth below the square-root scale. Use a much taller
height cutoff, larger than every coordinate in the window. Each remaining
steep path can hit at most one point. No cap estimate is needed for it.
-/

lemma tall_singleton {g : Line} (hf : F ⊆ range H) (hx : X ⊆ range H)
    (hm : ¬small H g.1) : (trace F X g).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx' z hz'
  obtain ⟨hx',y,hy,h₁⟩ := mem_filter.mp hx'
  obtain ⟨hz',w,hw,h₂⟩ := mem_filter.mp hz'
  by_contra hn
  refine hm (height_of_pair (y := y) (y' := w) hn ?_ ?_)
  · rw [h₁,h₂]; ring
  · have := mem_range.mp (hf hx')
    have := mem_range.mp (hf hz')
    have := mem_range.mp (hx hy)
    have := mem_range.mp (hx hw)
    unfold distance
    split <;> omega

lemma tall_discard (hf : F ⊆ range H) (hx : X ⊆ range H) (U : Finset Line) :
    ((high U H).biUnion (trace F X)).card ≤ U.card := by
  refine (card_biUnion_le_card_mul _ _ 1
    (fun g hg => tall_singleton hf hx (mem_filter.mp hg).2)).trans ?_
  rw [mul_one]
  exact card_filter_le _ _

def admissible (R u r : ℕ) (θ : ℝ) :=
  ∀ (T : Finset ℚ) (W : Finset Profile), (∀ x ∈ T, x = 0 ∨ small (2^(u*r)) x) →
    (∀ x ∈ T, profile x ∈ hull W) → W.card ≤ R*r → (T.card:ℝ) ≤ θ^r

lemma eventually_admissible (R u : ℕ) (ht : 1 < θ) :
    ∀ᶠ r : ℕ in atTop, admissible R u r θ := by
  filter_upwards [slope_rate ht (by norm_num : (0:ℝ) < 1) u R] with r hr T W hh hw hv
  simpa using hr T W hh hw hv

lemma path_estimate {J : Finset ℕ} {W : Finset Profile}
    (ht : admissible R u r θ) (hf : F ⊆ range (2^(u*r))) (hx : X ⊆ range (2^(u*r)))
    (hu : U.card ≤ R^r) (hw : W.card ≤ R*r) (hm : ∀ g ∈ U, profile g.1 ∈ hull W)
    (hy : ∀ x ∈ F, x ∈ J ∨ hits X U x) (hc : Cap F (k+1))
    (hB : ∀ G ⊆ F, Cap G k → (G.card:ℝ) ≤ E) (he : 0 ≤ E) :
    (F.card:ℝ) ≤ θ^r*X.card + 2*((R:ℝ)^r)^2*E + (J.card+(R:ℝ)^r) := by
  let H := 2^(u*r)
  let A := (high U H).biUnion (trace F X)
  let S := labels U H X
  have hl : ((low U H).card:ℝ) ≤ θ^r := by
    refine ht _ W ?_ ?_ hw
    · intro x hx'
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx'
      exact Or.inr (mem_filter.mp hg).2
    · intro x hx'
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx'
      exact hm _ (mem_filter.mp hg).1
  have hs : (S.card:ℝ) ≤ θ^r*X.card := by
    refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
    exact_mod_cast (show S.card ≤ (low U H).card*X.card from
      card_mul_le.trans (Nat.mul_le_mul_left _ card_image_le))
  have hj : ((J ∪ A).card:ℝ) ≤ J.card+(R:ℝ)^r := by
    exact_mod_cast (card_union_le J A).trans (Nat.add_le_add_left
      ((tall_discard hf hx U).trans hu) J.card)
  have hu' : ((U.image Prod.snd).card:ℝ) ≤ (R:ℝ)^r := by
    exact_mod_cast (show (U.image Prod.snd).card ≤ R^r from card_image_le.trans hu)
  refine (rational_budget (S := S) (T := U.image Prod.snd) (J := J ∪ A) ?_ hc hB he).trans ?_
  · intro x hx'
    rcases hy x hx' with h|h
    · exact Or.inl (mem_union_left _ h)
    · exact (label_hit H hx' h).imp_left (mem_union_right _)
  · gcongr

end Erdos749.Affine
