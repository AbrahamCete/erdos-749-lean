import Erdos749.LabelDigits

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Reparametrization need not preserve order, or reflect *any*
equations. It suffices that it is injective and preserves the
additive equations already present in the domain.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}


structure Embeds (X A : Finset ℕ) (θ : ℕ → ℕ) : Prop where
  mem : ∀ x ∈ X, θ x ∈ A
  inj : ∀ x ∈ X, ∀ y ∈ X, θ x = θ y → x = y
  add : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x+y=z+w → θ x+θ y=θ z+θ w

variable {θ : ℕ → ℕ}

lemma Embeds.refl (X : Finset ℕ) : Embeds X X id :=
  ⟨fun _ h => h,fun _ _ _ _ h => h,fun _ _ _ _ _ _ _ _ h => h⟩

theorem Model.pullback (h : Model A I f g) (ht : Embeds X A θ) :
    Model X I (fun c x => f c (θ x)) g := by
  refine ⟨fun x hx y hy he => ht.inj x hx y hy
    (h.sep _ (ht.mem _ hx) _ (ht.mem _ hy) he),?_⟩
  intro c hc a b
  by_cases hh : ∃ x ∈ X, ∃ y ∈ X, x+a=y+b
  · obtain ⟨x,hx,y,hy,he⟩ := hh
    obtain ⟨T,ht',hT⟩ := h.pal c hc (θ y) (θ x)
    refine ⟨T,ht',?_⟩
    intro z hz w hw hs
    exact hT _ (ht.mem _ hz) _ (ht.mem _ hw)
      (ht.add z hz y hy w hw x hx (by omega))
  · exact ⟨∅,by simp,fun _ hx _ hy he => (hh ⟨_,hx,_,hy,he⟩).elim⟩

def digitCopy (X : Finset ℕ) (g r : ℕ) :=
  ∃ (A : Finset ℕ) (θ b : ℕ → ℕ), Embeds X A θ ∧ A ⊆ range (weight b r) ∧
    (∀ c ∈ range r, 0 < b c) ∧ (∀ c ∈ range r, thin (place b c '' (A : Set ℕ)) g)

lemma digitCopy.coded (h : digitCopy X g r) : coded X (4*g) r := by
  obtain ⟨A,θ,b,he,ha,hb,ht⟩ := h
  simpa only [card_range] using ((digit_model ha hb ht).pullback he).coded

def radixCover (S : Set ℕ) (g r d : ℕ) :=
  ∀ M : ℕ, ∃ U : Finset (Finset ℕ), U.card ≤ d ∧ box S M ⊆ U.biUnion id ∧
    ∀ F ∈ U, digitCopy F g r

theorem radixCover.codes {S : Set ℕ} (h : radixCover S g r d) : localCodes S (4*g) r d := by
  intro M
  obtain ⟨U,hu,hx,ht⟩ := h M
  exact ⟨U,hu,hx,fun F hF => (ht _ hF).coded⟩

theorem radix_zero {S : Set ℕ} (h : radixCover S g r d) :
    upperLogDensity (S+S) = 0 ∧ (S+S).lowerDensity = 0 :=
  ⟨log_zero h.codes,lower_zero h.codes⟩

end Erdos749.Label
