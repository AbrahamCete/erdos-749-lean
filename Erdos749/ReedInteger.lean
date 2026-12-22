import Erdos749.ReedDial

/-! No change in ordered counts or missed fractions in the integer chart. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

def ways (n : ℕ) (X Y : Finset ℕ) (t : ℕ) :=
  (X ×ˢ Y).filter fun z => z.1 + z.2 ≡ t [MOD n]

def blanks (n : ℕ) (X Y : Finset ℕ) :=
  (range n).filter fun t => ¬(ways n X Y t).Nonempty

def Near (n : ℕ) (X Y : Finset ℕ) (ε : ℝ) :=
  (#(blanks n X Y) : ℝ) ≤ n * ε

def Ceiling (n : ℕ) (X Y : Finset ℕ) (P : ℕ) :=
  ∀ t, #(ways n X Y t) ≤ P

structure Panel (n : ℕ) (X : Finset ℕ) (ε : ℝ) (P : ℕ) : Prop where
  inside : X ⊆ range n
  peak : Ceiling n X X P
  cover : Near n X X ε

variable {R : Type*} [CommRing R] [Fintype R] {n t i j : ℕ} {X Y : Finset R}
  {U V : Finset ℕ} {ε : ℝ} {P : ℕ}

@[simp] lemma mem_ways : (i,j) ∈ ways n U V t ↔ i ∈ U ∧ j ∈ V ∧ i+j ≡ t [MOD n] := by
  simp [ways,and_assoc]

namespace Dial
variable (c : Dial R n)

lemma price (t : ℕ) :
    #(ways n (c.atoms X) (c.atoms Y) t) ≤ #(products X Y (c.read t)) := by
  refine card_le_card_of_injOn (fun a => (c.read a.1,c.read a.2)) ?_ ?_
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,he⟩ := mem_ways.mp hij
    exact mem_products.mpr ⟨(c.mem_atoms.mp hi).2,(c.mem_atoms.mp hj).2,
      (c.add i j).symm.trans ((c.same _ _).mpr he)⟩
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    obtain ⟨hi,hj,_⟩ := mem_ways.mp hij
    obtain ⟨hk,hl,_⟩ := mem_ways.mp hkl
    exact Prod.ext (c.within (c.mem_atoms.mp hi).1 (c.mem_atoms.mp hk).1 (congrArg Prod.fst he))
      (c.within (c.mem_atoms.mp hj).1 (c.mem_atoms.mp hl).1 (congrArg Prod.snd he))

lemma roof (h : ∀ z ∈ invertible R, #(products X Y z) ≤ P) :
    Ceiling n (c.atoms X) (c.atoms Y) P :=
  fun t => (c.price t).trans (h _ (mem_invertible.mpr (c.unit _)))

lemma convert {x y : R} (hx : x ∈ X) (hy : y ∈ Y) (hz : x*y = c.read t) :
    (ways n (c.atoms X) (c.atoms Y) t).Nonempty := by
  have hh : IsUnit (x*y) := hz.symm ▸ c.unit t
  obtain ⟨h₁,h₂⟩ := IsUnit.mul_iff.mp hh
  obtain ⟨i,hi,rfl⟩ := c.hit h₁
  obtain ⟨j,hj,rfl⟩ := c.hit h₂
  exact ⟨(i,j),mem_ways.mpr ⟨c.mem_atoms.mpr ⟨hi,hx⟩,c.mem_atoms.mpr ⟨hj,hy⟩,
    (c.same _ _).mp ((c.add _ _).trans hz)⟩⟩

lemma dark (X : Finset R) :
    #(blanks n (c.atoms X) (c.atoms X)) ≤ #(missing X) := by
  refine card_le_card_of_injOn c.read ?_ (c.inj.mono (coe_subset.mpr (filter_subset _ _)))
  intro t ht
  refine mem_missing.mpr ⟨c.unit _,?_⟩
  rintro ⟨⟨x,y⟩,h⟩
  obtain ⟨hx,hy,hz⟩ := mem_products.mp h
  exact (mem_filter.mp ht).2 (c.convert hx hy hz)

lemma panel (h : ∀ z ∈ invertible R, #(products X X z) ≤ P) (he : Covers X ε) :
    Panel n (c.atoms X) ε P := by
  refine ⟨filter_subset _ _,c.roof h,(Nat.cast_le.mpr (c.dark X)).trans ?_⟩
  rwa [← c.card]

end Dial

end Erdos749.Reed
