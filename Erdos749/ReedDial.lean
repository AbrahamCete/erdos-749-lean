import Erdos749.ReedSurface

/-! Reading the multiplicative construction as a compatible system of
ordinary cyclic integer periods. The high field is a CRT coordinate, not
an additive vector-space coordinate. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {R S : Type*} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
  {m n i j : ℕ}

structure Dial (R : Type*) [CommRing R] [Fintype R] (n : ℕ) where
  read : ℕ → R
  card : #(invertible R) = n
  unit : ∀ i, IsUnit (read i)
  add : ∀ i j, read (i + j) = read i * read j
  same : ∀ i j, read i = read j ↔ i ≡ j [MOD n]

namespace Dial
variable (c : Dial R n)

lemma within (hi : i < n) (hj : j < n) (he : c.read i = c.read j) : i = j := by
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using (c.same i j).mp he

lemma inj : Set.InjOn c.read ↑(range n) :=
  fun _ hi _ hj => c.within (mem_range.mp hi) (mem_range.mp hj)

lemma onto : (range n).image c.read = invertible R := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_invertible.mpr (c.unit i)
  · rw [c.card,card_image_of_injOn c.inj,card_range]

lemma hit {x : R} (hx : IsUnit x) : ∃ i < n, c.read i = x := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (c.onto.symm ▸ (mem_invertible.mpr hx))
  exact ⟨i,mem_range.mp hi,he⟩

def stack (d : Dial S m) (h : n.Coprime m) : Dial (R × S) (n*m) where
  read i := (c.read i,d.read i)
  card := by rw [unit_product,card_product,c.card,d.card]
  unit i := Prod.isUnit_iff.mpr ⟨c.unit _,d.unit _⟩
  add i j := Prod.ext (c.add _ _) (d.add _ _)
  same i j := by rw [Prod.mk.injEq,c.same,d.same,Nat.modEq_and_modEq_iff_modEq_mul h]

theorem field {K : Type*} [Field K] [Fintype K] (h : Fintype.card K = n) :
    Nonempty (Dial K (n-1)) := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card,h] at hx
  refine ⟨fun i => (x^i : Kˣ).val,by rw [field_volume,h],fun i => (x^i).isUnit,
    fun i j => by rw [pow_add]; rfl,fun i j => ?_⟩
  exact (show (x^i : Kˣ).val = (x^j : Kˣ).val ↔ x^i = x^j from
    ⟨Units.ext,fun he => congrArg Units.val he⟩).trans (by rw [pow_eq_pow_iff_modEq,hx])

def atoms (X : Finset R) := (range n).filter fun i => c.read i ∈ X

lemma mem_atoms {X : Finset R} : i ∈ c.atoms X ↔ i < n ∧ c.read i ∈ X := by
  simp [atoms]

lemma card_atoms {X : Finset R} (hX : X ⊆ invertible R) : #(c.atoms X) = #X := by
  rw [← card_image_of_injOn (c.inj.mono (show (↑(c.atoms X) : Set ℕ) ⊆ ↑(range n)
    from coe_subset.mpr (filter_subset _ _)))]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (c.mem_atoms.mp hi).2
  · intro hx
    obtain ⟨i,hi,rfl⟩ := c.hit (mem_invertible.mp (hX hx))
    exact mem_image.mpr ⟨i,c.mem_atoms.mpr ⟨hi,hx⟩,rfl⟩

end Dial

end Erdos749.Reed
