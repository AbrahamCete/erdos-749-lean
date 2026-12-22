import Erdos749.ReedInteger

/-! Ordinary quotient fibres. The high phase of any low representative
may change, but for each pair of representatives it translates one
cyclic sumset without changing the number of holes. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

def fibre (n m : ℕ) (X : Finset ℕ) (i : ℕ) :=
  (range m).filter fun u => i + n*u ∈ X

variable {R : Type*} [CommRing R] [Fintype R] {K : Type*} [Field K] [Fintype K]
    {n m i j t u v : ℕ} {X : Finset (R × K)}

def denied (X : Finset (R × K)) (x y : R) :=
  (invertible K).filter fun z => ¬∃ a b : K, (x,a) ∈ X ∧ (y,b) ∈ X ∧ a*b=z

namespace Dial
variable (c : Dial R n) (d : Dial K m) (h : n.Coprime m)
include h

lemma fibre_inj (i : ℕ) : Set.InjOn (fun u => d.read (i+n*u)) ↑(range m) := by
  intro u hu v hv he
  exact d.within (mem_range.mp hu) (mem_range.mp hv)
    ((d.same _ _).mpr (Nat.ModEq.cancel_left_of_coprime h.symm
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ((d.same _ _).mp he))))

lemma fibre_onto {x : K} (i : ℕ) (hx : IsUnit x) :
    ∃ u < m, d.read (i+n*u) = x := by
  have hh : (range m).image (fun u => d.read (i+n*u)) = invertible K := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      exact mem_invertible.mpr (d.unit _)
    · rw [card_image_of_injOn (d.fibre_inj h i),card_range,d.card]
  obtain ⟨u,hu,he⟩ := mem_image.mp (hh.symm ▸ (mem_invertible.mpr hx))
  exact ⟨u,mem_range.mp hu,he⟩

lemma fibre_hit {x : K} (hi : i < n) (hx : (c.read i,x) ∈ X) (hu : u < m)
    (he : d.read (i+n*u) = x) :
    u ∈ fibre n m ((c.stack d h).atoms X) i := by
  refine mem_filter.mpr ⟨mem_range.mpr hu,(c.stack d h).mem_atoms.mpr ⟨?_,?_⟩⟩
  · have := Nat.mul_le_mul_left n hu
    rw [Nat.mul_succ] at this
    omega
  · change (c.read (i+n*u),d.read (i+n*u)) ∈ X
    rwa [he,(c.same _ _).mpr (show i+n*u ≡ i [MOD n] from Nat.add_mul_mod_self_left ..)]

lemma fibre_convert (hi : i < n) (hj : j < n)
    (hs : ∃ a b : K, (c.read i,a) ∈ X ∧ (c.read j,b) ∈ X ∧ a*b=d.read (i+j+n*t)) :
    (ways m (fibre n m ((c.stack d h).atoms X) i)
      (fibre n m ((c.stack d h).atoms X) j) t).Nonempty := by
  obtain ⟨a,b,ha,hb,he⟩ := hs
  have hu : IsUnit (a*b) := he.symm ▸ d.unit _
  obtain ⟨hu,hv⟩ := IsUnit.mul_iff.mp hu
  obtain ⟨u,hu₁,rfl⟩ := d.fibre_onto h i hu
  obtain ⟨v,hv₁,rfl⟩ := d.fibre_onto h j hv
  refine ⟨(u,v),mem_ways.mpr ⟨c.fibre_hit d h hi ha hu₁ rfl,c.fibre_hit d h hj hb hv₁ rfl,?_⟩⟩
  rw [← d.add,show i+n*u+(j+n*v) = i+j+n*(u+v) by ring] at he
  exact Nat.ModEq.cancel_left_of_coprime h.symm
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ((d.same _ _).mp he))

theorem fibre_near {ε : ℝ} (hi : i < n) (hj : j < n)
    (hd : (#(denied X (c.read i) (c.read j)) : ℝ) ≤ ε * m) :
    Near m (fibre n m ((c.stack d h).atoms X) i) (fibre n m ((c.stack d h).atoms X) j) ε := by
  unfold Near
  rw [mul_comm (m:ℝ)]
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun t => d.read (i+j+n*t)) ?_
    ((d.fibre_inj h (i+j)).mono (coe_subset.mpr (filter_subset _ _))))) hd
  intro t ht
  exact mem_filter.mpr ⟨mem_invertible.mpr (d.unit _),fun hs => (mem_filter.mp ht).2
    (c.fibre_convert d h hi hj hs)⟩

end Dial

end Erdos749.Reed
