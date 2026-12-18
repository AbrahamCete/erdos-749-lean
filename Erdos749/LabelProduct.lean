import Erdos749.LabelDensity

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Additive applications. Any Freiman injection into a finite product
of Sidon sets suffices. For carries, replace exact additivity by a
bounded list of possible coordinate differences for each original gap.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

variable {G : Type} [AddCommGroup G] {l : α → ℕ → G}

def sidon (B : Set G) :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x+y=z+w → x=z ∨ x=w

def thin (B : Set G) (g : ℕ) :=
  ∀ d : G, d ≠ 0 → ∃ T : Finset (G × G), T.card ≤ g ∧
    ∀ x ∈ B, ∀ y ∈ B, x-y=d → (x,y) ∈ T

lemma sidon.thin {B : Set G} (h : sidon B) : thin B 1 := by
  intro d hd
  by_cases hh : ∃ x ∈ B, ∃ y ∈ B, x-y=d
  · obtain ⟨x,hx,y,hy,he⟩ := hh
    refine ⟨{(x,y)},by simp,?_⟩
    intro z hz w hw hzw
    have hu : z+y=w+x := by
      rw [add_comm w]
      exact sub_eq_sub_iff_add_eq_add.mp (hzw.trans he.symm)
    have h₁ := (h z hz y hy w hw x hx hu).resolve_left (by
      intro h; rw [h,sub_self] at hzw; exact hd hzw.symm)
    rw [h₁,add_comm w] at hu
    exact mem_singleton.mpr (Prod.ext h₁ (add_left_cancel hu).symm)
  · exact ⟨∅,by simp,fun x hx y hy he => (hh ⟨x,hx,y,hy,he⟩).elim⟩

def carries (A : Finset ℕ) (I : Finset α) (l : α → ℕ → G) (t : ℕ) :=
  ∀ c ∈ I, ∀ a b : ℕ, ∃ E : Finset G, E.card ≤ t ∧
    ∀ x ∈ A, ∀ y ∈ A, x+a=y+b → l c x - l c y ∈ E

/-- Components need not be Cartesian products. Arbitrary restrictions
and correlation between coordinates are allowed. -/
theorem carried (hs : separates A I l) (hc : carries A I l t)
    {B : α → Set G} (hb : ∀ c ∈ I, thin (B c) g)
    (hl : ∀ c ∈ I, ∀ x ∈ A, l c x ∈ B c) :
    Model A I l (t*g) := by
  refine ⟨hs,?_⟩
  intro c h a b
  obtain ⟨E,he,hE⟩ := hc c h a b
  have ht (d : G) : ∃ T : Finset (G × G), T.card ≤ g ∧
      ∀ x ∈ B c, ∀ y ∈ B c, x ≠ y → x-y=d → (x,y) ∈ T := by
    by_cases hd : d = 0
    · exact ⟨∅,by simp,fun _ _ _ _ hxy hx => (hxy (sub_eq_zero.mp (hx.trans hd))).elim⟩
    · obtain ⟨T,ht,hu⟩ := hb c h d hd
      exact ⟨T,ht,fun x hx y hy _ => hu x hx y hy⟩
  choose T hT hu using ht
  refine ⟨E.biUnion T,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _d ∈ E, g := sum_le_sum fun d _ => hT d
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ he
  · intro x hx y hy he hxy
    exact mem_biUnion.mpr ⟨_,hE _ hx _ hy he,hu _ _ (hl _ h _ hx) _ (hl _ h _ hy) hxy rfl⟩

def freiman (A : Finset ℕ) (I : Finset α) (l : α → ℕ → G) :=
  ∀ c ∈ I, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x+y=z+w → l c x+l c y=l c z+l c w

lemma freiman.exact (h : freiman A I l) : carries A I l 1 := by
  intro c hc a b
  by_cases hh : ∃ x ∈ A, ∃ y ∈ A, x+a=y+b
  · obtain ⟨x,hx,y,hy,he⟩ := hh
    refine ⟨{l c x-l c y},by simp,?_⟩
    intro z hz w hw hw'
    apply mem_singleton.mpr
    exact sub_eq_sub_iff_add_eq_add.mpr (h c hc z hz y hy x hx w hw (by omega))
  · exact ⟨∅,by simp,fun _ hx _ hy he => (hh ⟨_,hx,_,hy,he⟩).elim⟩

theorem product (hs : separates A I l) (hc : freiman A I l)
    {B : α → Set G} (hb : ∀ c ∈ I, sidon (B c))
    (hl : ∀ c ∈ I, ∀ x ∈ A, l c x ∈ B c) :
    Model A I l 1 := carried hs hc.exact (fun c h => (hb c h).thin) hl

end Erdos749.Label
