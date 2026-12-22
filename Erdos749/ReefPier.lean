import Erdos749.ReefCogs
import Erdos749.ReefShave

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Erdos749.Reef.Dial

/-- An entire subfield period. Both carries at flattening are covered. -/
def Ordinary (a M : ℕ) := ∃ l : ℕ, 0 < l ∧ l ∣ a ∧ M = 3^l-1 ∧ 4 ∣ M

def Complete (R : ℕ) (X : Finset ℕ) := ∀ t, ∃ x ∈ X, ∃ y ∈ X, x+y ≡ t [MOD R]

lemma sub_period [NeZero R] [NeZero M] (hl : 0 < l) (h : M ∣ R)
    (he : M = 3^l-1) (c : Cyclic a R) :
    ∃ c' : Cyclic l M, ∀ x : ℕ, c'.w x = spin c M x := by
  let f (z : ZMod M) := spin c M z.val
  have home' (z) : f z ∈ cell 3 l := by
    have hh : 3^l = M+1 := by rw [he,Nat.sub_add_cancel (one_le_pow₀ (by decide))]
    rw [in_cell,orbit,iterateFrobenius_def,hh,pow_succ]
    exact (by rw [show (f z)^M = 1 from spin_one c h _,one_mul])
  have inj : Function.Injective f := by
    intro x y heq
    exact ZMod.val_injective M (((eq_iff c (NeZero.pos _) h).mp heq).eq_of_lt_of_lt
      x.val_lt y.val_lt)
  obtain ⟨X,hx,hs⟩ := circle hl
  have all : univ.image f = X := by
    apply eq_of_subset_of_card_le
    · intro x hn
      obtain ⟨z,_,rfl⟩ := mem_image.mp hn
      exact (hs _).mpr ⟨nz c _ _,home' _⟩
    rw [card_image_of_injective _ inj,card_univ,ZMod.card,hx,he]
  refine ⟨⟨f,?_,fun z => nz c _ _,home',inj,?_⟩,?_⟩
  · intro x y
    rw [show f x * f y = spin c M (x.val+y.val) from (Dial.add ..).symm]
    exact (eq_iff c (NeZero.pos _) h).mpr (by rw [ZMod.val_add];exact Nat.mod_modEq _ _)
  · intro x hx hn
    obtain ⟨z,_,hz⟩ := mem_image.mp (show x ∈ univ.image f by rw [all];exact (hs _).mpr ⟨hn,hx⟩)
    exact ⟨z,hz⟩
  · intro x
    exact (eq_iff c (NeZero.pos _) h).mpr (by rw [ZMod.val_natCast];exact Nat.mod_modEq _ _)

def repsNat (X : Finset (ZMod M)) := X.image ZMod.val

lemma repsNat_sits [NeZero M] (X : Finset (ZMod M)) : Sits M (repsNat X) := by
  intro t ht
  obtain ⟨z,_,rfl⟩ := mem_image.mp ht
  exact z.val_lt

lemma repsNat_cast [NeZero M] {X : Finset (ZMod M)} {t : ℕ} (ht : t ∈ repsNat X) :
    (↑t : ZMod M) ∈ X := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  rwa [ZMod.natCast_zmod_val]

lemma repsNat_complete [NeZero M] {X : Finset (ZMod M)} (h : Covers X X) :
    Complete M (repsNat X) := by
  intro t
  obtain ⟨x,hx,y,hy,he⟩ := h t
  exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he)⟩

lemma Complete.rich {X : Finset ℕ} (h : Complete M X) : Rich M X 1 := by
  rcases eq_or_ne M 0 with rfl|hm
  · simp [Rich]
  have incl : range M ⊆ (X ×ˢ X).image fun t => (t.1+t.2)%M := by
    intro a ha
    obtain ⟨x,hx,y,hy,he⟩ := h a
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      (show (x+y)%M=a%M from he).trans (Nat.mod_eq_of_lt (mem_range.mp ha))⟩
  simpa [Rich,pow_two] using (card_le_card incl).trans card_image_le

end Erdos749.Reef
