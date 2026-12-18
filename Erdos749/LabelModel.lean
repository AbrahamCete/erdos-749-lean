import Erdos749.Ways

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
A difference palette is weaker than a Sidon hypothesis. For a fixed
gap, each coordinate permits at most g *different pairs of unequal
letters*. Equal letters are unrestricted. Thus actual differences in
a product may have arbitrarily large multiplicity.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

def palettes (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) (g : ℕ) :=
  ∀ c ∈ I, ∀ a b : ℕ, ∃ T : Finset (β × β), T.card ≤ g ∧
    ∀ x ∈ A, ∀ y ∈ A, x+a=y+b → f c x ≠ f c y → (f c x,f c y) ∈ T

def separates (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) :=
  ∀ x ∈ A, ∀ y ∈ A, (∀ c ∈ I, f c x = f c y) → x = y

structure Model (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) (g : ℕ) : Prop where
  sep : separates A I f
  pal : palettes A I f g

def front (A : Finset ℕ) (i : ℕ) := A ∩ range (16^i)

def hot (A : Finset ℕ) (s i : ℕ) := 4^i ≤ 4^s * (front A i).card

def levels (A : Finset ℕ) (s a N : ℕ) := (Ico a (a+N)).filter (hot A s)

def apart (I : Finset α) (f : α → ℕ → β) (p : Pair) :=
  ∀ c ∈ I, f c p.1 ≠ f c p.2

lemma Model.short {S : Finset Pair} {a b : ℕ} (h : Model A I f g)
    (hs : ∀ p ∈ S, (p.1 ∈ A ∧ p.2 ∈ A) ∧ apart I f p ∧ p.1+a=p.2+b) :
    S.card ≤ g^I.card := by
  have hp (c : I) := h.pal c c.property a b
  choose T hT ht using hp
  let code (p : Pair) (c : I) := (f c p.1,f c p.2)
  have he : S.card ≤ (Fintype.piFinset T).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro p hp
      obtain ⟨⟨hx,hy⟩,ha,hb⟩ := hs _ hp
      exact Fintype.mem_piFinset.mpr fun c => ht c _ hx _ hy hb (ha c c.property)
    · intro p hp q hq he
      obtain ⟨⟨hx,hy⟩,_⟩ := hs _ hp
      obtain ⟨⟨hu,hv⟩,_⟩ := hs _ hq
      exact Prod.ext (h.sep _ hx _ hu fun c hc => congrArg Prod.fst (congrFun he ⟨c,hc⟩))
        (h.sep _ hy _ hv fun c hc => congrArg Prod.snd (congrFun he ⟨c,hc⟩))
  refine he.trans ?_
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _c : I, g := prod_le_prod (fun c _ => hT c)
    _ = _ := by simp

lemma Model.near {S : Finset Pair} (h : Model A I f g)
    (hs : ∀ p ∈ S, (p.1 ∈ A ∧ p.2 ∈ A) ∧ apart I f p ∧
      p.1 < p.2+d ∧ p.2 < p.1+d) :
    S.card ≤ 2*d*g^I.card := by
  let label (p : Pair) := p.1+d-p.2
  have hh : Set.MapsTo label S (range (2*d)) := by
    intro p hp
    obtain ⟨_,_,h₁,h₂⟩ := hs _ hp
    apply mem_range.mpr
    dsimp [label]
    omega
  rw [card_eq_sum_card_fiberwise hh]
  calc
    _ ≤ ∑ _n ∈ range (2*d), g^I.card := by
      refine sum_le_sum fun n _ => h.short (a := d) (b := n) ?_
      intro p hp
      obtain ⟨hu,hv⟩ := mem_filter.mp hp
      obtain ⟨ha,hb,h₁,h₂⟩ := hs _ hu
      refine ⟨ha,hb,?_⟩
      dsimp [label] at hv
      omega
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

end Erdos749.Label
