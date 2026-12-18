import Erdos749.LineWindow

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

/-!
No arithmetic restriction on affine coefficients is needed. A real line
with two distinct integer abscissae and integral ordinates is rational;
on fewer points its lattice incidences can be covered by a constant.
-/

abbrev RealLine := ℝ × ℝ

def onLine (g : RealLine) (x y : ℕ) := (x:ℝ) = g.1*y+g.2

lemma rationalize (g : RealLine) :
    ∃ f : Line, ∀ x y, onLine g x y → (x:ℚ) = f.1*y+f.2 := by
  by_cases h : ∃ x y, onLine g x y
  · obtain ⟨x,y,h⟩ := h
    by_cases h' : ∃ z w, onLine g z w ∧ y ≠ w
    · obtain ⟨z,w,h',hn⟩ := h'
      let m := ((x:ℚ)-z)/((y:ℚ)-w)
      let t := (x:ℚ)-m*y
      have hm : (m:ℝ) = g.1 := by
        unfold m
        push_cast
        rw [div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast hn : (y:ℝ) ≠ w))]
        rw [show (x:ℝ) = _ from h,show (z:ℝ) = _ from h']
        ring
      have ht : (t:ℝ) = g.2 := by
        unfold t
        push_cast
        rw [hm,show (x:ℝ) = _ from h]
        ring
      refine ⟨(m,t),?_⟩
      intro a b ha
      change (a:ℚ) = m*b+t
      have hh : (a:ℝ) = (m:ℝ)*b+(t:ℝ) := by rw [hm,ht]; exact ha
      exact_mod_cast hh
    · refine ⟨(0,x),?_⟩
      intro z w hz
      have he : y=w := by_contra fun hn => h' ⟨z,w,hz,hn⟩
      subst w
      have hh : (x:ℝ) = z := Eq.trans h (Eq.symm hz)
      simp [show z=x by exact_mod_cast hh.symm]
  · exact ⟨(0,0),fun x y hx => False.elim (h ⟨x,y,hx⟩)⟩

def misses (F X : Finset ℕ) (D : Finset RealLine) :=
  F.filter fun x => ¬∃ g ∈ D, ∃ y ∈ X, onLine g x y

lemma real_cover (D : Finset RealLine) (hd : D.card ≤ R)
    (hm : ((misses (Z (n+1)) (Z n) D).card:ℝ) ≤ E) : Cover Z R E n := by
  choose f hf using rationalize
  refine ⟨D.image f,_,card_image_le.trans hd,hm,?_⟩
  intro x hx
  by_cases h : ∃ g ∈ D, ∃ y ∈ Z n, onLine g x y
  · obtain ⟨g,hg,y,hy,he⟩ := h
    exact Or.inr ⟨_,mem_image_of_mem _ hg,y,hy,hf _ x y he⟩
  · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)

def fresh (Z : ℕ → Finset ℕ) (R : ℕ) (E : ℝ) (n : ℕ) :=
  ∀ D : Finset RealLine, D.card ≤ R → E < (misses (Z (n+1)) (Z n) D).card

lemma fresh_iff : fresh Z R E n ↔ ¬Cover Z R E n := by
  refine ⟨?_,fun h D hd => lt_of_not_ge (fun hm => h (real_cover D hd hm))⟩
  rintro h ⟨U,J,hu,hj,hc⟩
  let f : Line → RealLine := fun g => (g.1,g.2)
  have he : misses (Z (n+1)) (Z n) (U.image f) ⊆ J := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    rcases hc x hx with h|⟨g,hg,y,hy,he⟩
    · exact h
    · apply False.elim
      refine hh ⟨_,mem_image_of_mem _ hg,y,hy,?_⟩
      change (x:ℝ) = (g.1:ℝ)*y+(g.2:ℝ)
      exact_mod_cast he
  exact (h _ (card_image_le.trans hu)).not_ge
    ((Nat.cast_le.mpr (card_le_card he)).trans hj)

end Erdos749.Affine
