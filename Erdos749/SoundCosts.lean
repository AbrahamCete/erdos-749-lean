import Erdos749.SoundPrelist

/-! A calculus for counting a projection, with no charge for the
multiplicity of witnesses. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}


variable {α β : Type*} {P Q : α → Prop} {U : Finset β} {d : ℕ}

def Costs (P : α → Prop) (n : ℕ) := ∀ T : Finset α, (∀ x ∈ T, P x) → #T ≤ n

lemma Costs.weaken (h : Costs P n) (hn : n ≤ m) : Costs P m :=
  fun T hT => (h T hT).trans hn

lemma Costs.restrict (h : Costs P n) (hh : ∀ x, Q x → P x) : Costs Q n :=
  fun T hT => h T fun x hx => hh x (hT x hx)

lemma Costs.plain (U : Finset α) (h : ∀ x, P x → x ∈ U) : Costs P #U :=
  fun _ hT => card_le_card fun x hx => h x (hT x hx)

lemma Costs.inject (U : Finset β) (f : α → β)
    (h : ∀ x, P x → f x ∈ U)
    (hu : ∀ x y, P x → P y → f x = f y → x=y) : Costs P #U :=
  fun _ hT => card_le_card_of_injOn f (fun x hx => h x (hT x hx))
    (fun x hx y hy => hu x y (hT x hx) (hT y hy))

lemma Costs.project (U : Finset β) (f : β → α)
    (h : ∀ x, P x → ∃ y ∈ U, f y = x) : Costs P #U :=
  (Costs.plain (U.image f) (fun x hx => mem_image.mpr (h x hx))).weaken card_image_le

lemma Costs.sum (U : Finset β) (F : β → α → Prop) (g : β → ℕ)
    (h : ∀ x, P x → ∃ y ∈ U, F y x) (hb : ∀ y ∈ U, Costs (F y) (g y)) :
    Costs P (∑ y ∈ U, g y) := by
  intro T hT
  let G (y : β) := T.filter (F y)
  have he : T ⊆ U.biUnion G := by
    intro x hx
    obtain ⟨y,hy,hh⟩ := h x (hT x hx)
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,hh⟩⟩
  exact (card_le_card he).trans (card_biUnion_le.trans
    (sum_le_sum fun y hy => hb y hy _ fun _ hz => (mem_filter.mp hz).2))

lemma Costs.uniform (U : Finset β) (F : β → α → Prop)
    (h : ∀ x, P x → ∃ y ∈ U, F y x) (hb : ∀ y ∈ U, Costs (F y) n) :
    Costs P (#U * n) := by
  simpa only [sum_const,smul_eq_mul] using Costs.sum U F (fun _ => n) h hb

lemma Costs.via (U : Finset β) (f : α → β)
    (h : ∀ x, P x → f x ∈ U)
    (hb : ∀ y ∈ U, Costs (fun x => P x ∧ f x = y) n) : Costs P (#U*n) :=
  Costs.uniform U (fun y x => P x ∧ f x = y) (fun x hx => ⟨_,h x hx,hx,rfl⟩) hb

lemma Costs.add (h : Costs P n) (g : Costs Q m) : Costs (fun x => P x ∨ Q x) (n+m) := by
  intro T hT
  have he : T ⊆ T.filter P ∪ T.filter Q := by
    intro x hx
    simp only [mem_union,mem_filter,hx,true_and]
    exact hT x hx
  exact (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add
    (h _ fun _ hy => (mem_filter.mp hy).2) (g _ fun _ hy => (mem_filter.mp hy).2)))

def PairAt (X Y : Finset ℕ) (t x : ℕ) := x ∈ X ∧ ∃ y ∈ Y, x+y=t

variable {X Y : Finset ℕ}

lemma Costs.flip (h : Costs (PairAt X Y t) n) : Costs (PairAt Y X t) n := by
  intro T hT
  let f (x : ℕ) := t-x
  have hh (x : ℕ) (hx : x ∈ T) : PairAt X Y t (f x) ∧ x ≤ t := by
    obtain ⟨hx,y,hy,he⟩ := hT x hx
    rw [show f x=y by unfold f; omega]
    exact ⟨⟨hy,x,hx,by omega⟩,by omega⟩
  have hI : Set.InjOn f ↑T := by
    intro x hx y hy he
    have := (hh x hx).2
    have := (hh y hy).2
    unfold f at he
    omega
  rw [← card_image_of_injOn hI]
  refine h _ ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact (hh x hx).1

lemma Costs.pull (h : Costs Q n) (f : α → α) (hf : ∀ x, P x → Q (f x))
    (hinj : ∀ x y, P x → P y → f x = f y → x=y) : Costs P n := by
  intro T hT
  have hI : Set.InjOn f ↑T := fun x hx y hy => hinj x y (hT x hx) (hT y hy)
  rw [← card_image_of_injOn hI]
  refine h _ ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hf x (hT x hx)

end Erdos749.Sound
