import Erdos749.FiniteGuards

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
/-! Each proposed split creates two fans. Each fan has at most one
edge at any target. A collision of the two fans can be forbidden at
quadratic cost, including contacts with either diagonal. -/

def fan (F : Finset ℕ) (x u : ℕ) : Prop := ∃ a ∈ insert x F, x+a=u

def pins (F : Finset ℕ) : Finset (Option ℕ) := insert none (F.image some)

def point (x : ℕ) (a : Option ℕ) := x + a.getD x

lemma pins_card (F : Finset ℕ) : (pins F).card ≤ F.card+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

lemma point_incr (a : Option ℕ) : StrictMono fun x => point x a := by
  intro x y h
  cases a <;> simp only [point,Option.getD] <;> omega

lemma locate (h : fan F x u) : ∃ a ∈ pins F, point x a = u := by
  obtain ⟨a,ha,hu⟩ := h
  rcases mem_insert.mp ha with rfl|ha
  · exact ⟨none,mem_insert_self ..,hu⟩
  · exact ⟨some a,mem_insert_of_mem (mem_image_of_mem _ ha),hu⟩

lemma cover_rows {α : Type} (I : Finset α) (P : ℕ → Prop) (f : α → ℕ → Prop)
    (h : ∀ x ∈ V, P x → ∃ a ∈ I, f a x)
    (hu : ∀ a ∈ I, ∀ x ∈ V, ∀ y ∈ V, f a x → f a y → x=y) :
    (V.filter P).card ≤ I.card := by
  have hs : V.filter P ⊆ I.biUnion fun a => V.filter (f a) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨a,ha,hf⟩ := h x hx hp
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,hf⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ I, 1 := by
      refine sum_le_sum fun a ha => card_le_one.mpr ?_
      intro x hx y hy
      exact hu a ha x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (mem_filter.mp hx).2 (mem_filter.mp hy).2
    _ = _ := by simp

lemma collide (F : Finset ℕ) (V : Finset ℕ) (t : ℕ) :
    (V.filter fun x => ∃ u, fan F x u ∧ fan F (t-x) u).card ≤ (F.card+1)^2 := by
  have hh : ((pins F) ×ˢ (pins F)).card ≤ (F.card+1)^2 := by
    rw [card_product, sq]
    exact Nat.mul_le_mul (pins_card F) (pins_card F)
  apply le_trans _ hh
  apply cover_rows _ _ (fun ab x => point x ab.1 = point (t-x) ab.2)
  · rintro x _ ⟨u,hx,hy⟩
    obtain ⟨a,ha,xa⟩ := locate hx
    obtain ⟨b,hb,yb⟩ := locate hy
    exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,xa.trans yb.symm⟩
  · intro ab _ x _ y _ hx hy
    rcases lt_trichotomy x y with h|h|h
    · have h₁ := point_incr ab.1 h
      have h₂ := (point_incr ab.2).monotone (show t-y ≤ t-x by omega)
      exact False.elim ((h₁.trans_le (hy.le.trans (h₂.trans hx.ge))).false)
    · exact h
    · have h₁ := point_incr ab.1 h
      have h₂ := (point_incr ab.2).monotone (show t-x ≤ t-y by omega)
      exact False.elim ((h₁.trans_le (hx.le.trans (h₂.trans hy.ge))).false)

lemma touch {f : ℕ → ℕ} (hf : Set.InjOn f V) (F : Finset ℕ) (u : ℕ) :
    (V.filter fun x => fan F (f x) u).card ≤ F.card+1 := by
  apply le_trans _ (pins_card F)
  apply cover_rows _ _ (fun a x => point (f x) a = u)
  · exact fun _ _ h => locate h
  · intro a _ x hx y hy hx' hy'
    exact hf hx hy ((point_incr a).injective (hx'.trans hy'.symm))

def contact (F : Finset ℕ) (t x u : ℕ) := fan F x u ∨ fan F (t-x) u

lemma traffic (hV : ∀ x ∈ V, x ≤ t) (F : Finset ℕ) (u : ℕ) :
    (V.filter fun x => contact F t x u).card ≤ 2*(F.card+1) := by
  have hs : (V.filter fun x => contact F t x u) ⊆
      (V.filter fun x => fan F x u) ∪ V.filter (fun x => fan F (t-x) u) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_union.mpr (Or.imp (fun e => mem_filter.mpr ⟨hx,e⟩)
      (fun e => mem_filter.mpr ⟨hx,e⟩) h)
  apply (card_le_card hs).trans
  rw [two_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add (touch (f:=id) (by intro a _ b _ hab; exact hab) F u)
    (touch (f:=fun x => t-x) ?_ F u))
  intro x hx y hy hxy
  have := hV x hx
  have := hV y hy
  dsimp at hxy
  omega

def clear (V F : Finset ℕ) (t : ℕ) :=
  V.filter fun x => ¬ ∃ u, fan F x u ∧ fan F (t-x) u

lemma plentiful (F V : Finset ℕ) (t : ℕ) :
    V.card ≤ (F.card+1)^2 + (clear V F t).card := by
  have h := collide F V t
  unfold clear
  have hc := card_filter_add_card_filter_not (s:=V) (fun x => ∃ u, fan F x u ∧ fan F (t-x) u)
  omega

end Erdos749.Hearth
