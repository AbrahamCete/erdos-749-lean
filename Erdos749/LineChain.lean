import Erdos749.RationalSplit

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

/-!
Affine maps may change arbitrarily between steps. Their products need
not have bounded height, but their valuation profiles lie in a space
of dimension at most the total number of maps, not the number of paths.
-/

def hits (X : Finset ℕ) (U : Finset Line) (x : ℕ) :=
  ∃ g ∈ U, ∃ y ∈ X, (x:ℚ) = g.1*y+g.2

def Cover (Z : ℕ → Finset ℕ) (R : ℕ) (E : ℝ) (j : ℕ) :=
  ∃ (U : Finset Line) (J : Finset ℕ), U.card ≤ R ∧ (J.card:ℝ) ≤ E ∧
    ∀ x ∈ Z (j+1), x ∈ J ∨ hits (Z j) U x

lemma Cover.mono {E' : ℝ} (h : Cover Z R E n) (he : E ≤ E') : Cover Z R E' n := by
  obtain ⟨U,J,hu,hj,hc⟩ := h
  exact ⟨U,J,hu,hj.trans he,hc⟩

def after (g f : Line) : Line := (g.1*f.1,g.1*f.2+g.2)

def descend (U : Finset Line) (J : Finset ℕ) :=
  (U ×ˢ J).image (fun z => ⌊z.1.1*(z.2:ℚ)+z.1.2⌋₊)

lemma hits_chain {Y J : Finset ℕ}
    (h : ∀ y ∈ Y, y ∈ J ∨ hits X U y) {x : ℕ} (hx : hits Y V x) :
    x ∈ descend V J ∨ hits X ((V ×ˢ U).image (fun z => after z.1 z.2)) x := by
  obtain ⟨g,hg,y,hy,he⟩ := hx
  rcases h y hy with h'|⟨f,hf,z,hz,hy'⟩
  · exact Or.inl (mem_image.mpr ⟨(g,y),mem_product.mpr ⟨hg,h'⟩,by
      simp only [← he,Nat.floor_natCast]⟩)
  · refine Or.inr ⟨after g f,mem_image.mpr ⟨(g,f),mem_product.mpr ⟨hg,hf⟩,rfl⟩,z,hz,?_⟩
    rw [he,hy']
    dsimp only [after]
    ring

lemma errors_chain {J K : Finset ℕ} (hv : V.card ≤ R) (he : 0 ≤ E)
    (hj : (J.card:ℝ) ≤ ((R:ℝ)+1)^r * E) (hk : (K.card:ℝ) ≤ E) :
    (((descend V J) ∪ K).card:ℝ) ≤ ((R:ℝ)+1)^(r+1)*E := by
  have hh : (descend V J).card ≤ R*J.card :=
    card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul_right _ hv))
  have ht : (((descend V J) ∪ K).card:ℝ) ≤ (R:ℝ)*J.card+K.card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right hh K.card)
  refine ht.trans ?_
  rw [pow_succ',add_mul,add_mul,one_mul,mul_assoc (R:ℝ)]
  have h₁ : E ≤ ((R:ℝ)+1)^r * E :=
    le_mul_of_one_le_left he (one_le_pow₀ (by simp))
  exact add_le_add (mul_le_mul_of_nonneg_left hj (by positivity)) (hk.trans h₁)

lemma profile_chain {W : Finset Profile}
    (hw : ∀ g ∈ U, profile g.1 ∈ hull W)
    (g : Line) (hg : g ∈ (V ×ˢ U).image (fun z => after z.1 z.2)) :
    profile g.1 ∈ hull (V.image (fun g => profile g.1) ∪ W) := by
  obtain ⟨⟨f,g⟩,hz,rfl⟩ := mem_image.mp hg
  obtain ⟨hf,hg⟩ := mem_product.mp hz
  apply profile_mul_mem
  · exact Submodule.subset_span (mem_union_left _ (mem_image_of_mem _ hf))
  · exact (Submodule.span_mono
      (show (↑W : Set Profile) ⊆ ↑(V.image (fun g => profile g.1) ∪ W)
        from fun _ h => mem_union_right _ h)) (hw g hg)

theorem line_chain (he : 0 ≤ E) (h : ∀ j, n ≤ j → j < n+r → Cover Z R E j) :
    ∃ (U : Finset Line) (J : Finset ℕ) (W : Finset Profile),
      U.card ≤ R^r ∧ (J.card:ℝ) ≤ ((R:ℝ)+1)^r * E ∧
      W.card ≤ R*r ∧ (∀ g ∈ U, profile g.1 ∈ hull W) ∧
      ∀ x ∈ Z (n+r), x ∈ J ∨ hits (Z n) U x := by
  induction r with
  | zero =>
    refine ⟨{(1,0)},∅,∅,by simp,by simpa using he,by simp,?_,?_⟩
    · simp
    · intro x hx
      exact Or.inr ⟨(1,0),by simp,x,hx,by simp⟩
  | succ r ih =>
    obtain ⟨U,J,W,hu,hj,hw,hh,hc⟩ := ih (fun j hj hj' => h j hj (by omega))
    obtain ⟨V,K,hv,hk,ht⟩ := h (n+r) (by omega) (by omega)
    refine ⟨(V ×ˢ U).image (fun z => after z.1 z.2),descend V J ∪ K,
      V.image (fun g => profile g.1) ∪ W,?_,errors_chain hv he hj hk,?_,profile_chain hh,?_⟩
    · rw [pow_succ']
      exact card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul hv hu))
    · rw [mul_add,mul_one,add_comm]
      exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hv) hw)
    intro x hx
    rcases ht x hx with hk|hh'
    · exact Or.inl (mem_union_right _ hk)
    · exact (hits_chain hc hh').imp_left (mem_union_left _)

end Erdos749.Affine
