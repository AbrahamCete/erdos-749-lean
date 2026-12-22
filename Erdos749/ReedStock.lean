import Erdos749.ReedMall

/-! The two coverage tests on actual unit groups. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {R : Type*} [CommRing R] [Fintype R]

def stock (E : Word →+* R) (u : Finset Word) :=
  ((u ×ˢ u).image fun t => E (t.1 * t.2)) ∩ invertible R

def missing (X : Finset R) := (invertible R).filter fun z => ¬(products X X z).Nonempty

variable {E : Word →+* R} {u : Finset Word} {x : R} {s : ℕ}

lemma mem_stock : x ∈ stock E u ↔
    ∃ p ∈ u, ∃ q ∈ u, IsUnit (E p) ∧ IsUnit (E q) ∧ E (p * q) = x := by
  constructor
  · intro hx
    obtain ⟨hx,hh⟩ := mem_inter.mp hx
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    have hu := mem_invertible.mp hh
    rw [map_mul, IsUnit.mul_iff] at hu
    exact ⟨p,hp,q,hq,hu.1,hu.2,rfl⟩
  · rintro ⟨p,hp,q,hq,h₁,h₂,rfl⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩,
      mem_invertible.mpr (by rw [map_mul]; exact h₁.mul h₂)⟩

@[simp] lemma mem_missing {X : Finset R} : x ∈ missing X ↔
    IsUnit x ∧ ¬(products X X x).Nonempty := by
  simp only [missing,mem_filter,mem_invertible]

lemma blank {X : Finset R} {p q : R} (h : x ∈ missing X)
    (hp : p ∈ X) (hq : q ∈ X) (he : p*q = x) : False :=
  (mem_missing.mp h).2 ⟨(p,q),mem_products.mpr ⟨hp,hq,he⟩⟩

theorem listing_missing (a : Fin s → R) :
    missing (listing E u a) ⊆ dark (stock E u) a := by
  intro x hx
  refine mem_filter.mpr ⟨mem_invertible.mpr (mem_missing.mp hx).1,?_⟩
  rintro ⟨i,hi,j,hj,h⟩
  obtain ⟨p,hp,q,hq,h₁,h₂,hpq⟩ := mem_stock.mp h
  have he := offer_covered (f:=fun _ : Unit => tag a i) (g:=fun _ : Unit => tag a j)
    hp hq (mem_singleton_self ()) (mem_singleton_self ()) h₁ h₂ hpq
  obtain ⟨⟨v,w⟩,hw⟩ := he
  obtain ⟨hv,hw,hh⟩ := mem_products.mp hw
  exact blank hx (stored hi hv) (stored hj hw) hh

variable {K : Type*} [Field K] [Fintype K] {h : ℕ} (H : Place K h)

/-- The count of old and new unit pairs is an exact product. -/
theorem unit_product (R K : Type*) [CommRing R] [CommRing K] [Fintype R] [Fintype K] :
    invertible (R × K) = invertible R ×ˢ invertible K := by
  ext
  simp [Prod.isUnit_iff]

theorem field_volume (K : Type*) [Field K] [Fintype K] :
    #(invertible K) = Fintype.card K - 1 := by
  have he : invertible K = univ.erase 0 := by
    ext x; simp [isUnit_iff_ne_zero]
  rw [he,card_erase_of_mem (mem_univ _),card_univ]

def residueMiss (X : Finset (R × K)) (x : R) :=
  (invertible K).filter (fun y => (x,y) ∈ missing X)

lemma total_miss (X : Finset (R × K)) :
    #(missing X) ≤ ∑ x ∈ invertible R, #(residueMiss X x) := by
  have hs : Set.MapsTo (Prod.fst : R × K → R) (↑(missing X)) (↑(invertible R)) :=
    fun z hz => mem_invertible.mpr (Prod.isUnit_iff.mp (mem_missing.mp hz).1).1
  rw [card_eq_sum_card_fiberwise hs]
  refine sum_le_sum fun x _ => card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hh⟩ := mem_filter.mp h
    change a = x at hh
    subst x
    change (a,b) ∈ missing X at ha
    change b ∈ residueMiss X a
    have hu : IsUnit (a,b) := (mem_missing.mp ha).1
    have hb : IsUnit b := (Prod.isUnit_iff.mp hu).2
    exact mem_filter.mpr ⟨mem_invertible.mpr hb,ha⟩
  · intro a ha b hb he
    obtain ⟨_,ha⟩ := mem_filter.mp ha
    obtain ⟨_,hb⟩ := mem_filter.mp hb
    exact Prod.ext (ha.trans hb.symm) he

lemma extension_hole (hu : ∀ p ∈ u, H.read p ≠ 0) {a : Fin s → R}
    (S : Finset (Vertex (Label s) K)) (hx : lit (stock E u) a x) :
    ∃ i ∈ tags s, ∃ j ∈ tags s,
      #(residueMiss (extension E H u a S) x) ≤ #(holes S i j) := by
  obtain ⟨i,hi,j,hj,h⟩ := hx
  obtain ⟨p,hp,q,hq,h₁,h₂,hpq⟩ := mem_stock.mp h
  have hn : H.read (p*q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hu _ hp) (hu _ hq)
  refine ⟨i,hi,j,hj,card_le_card_of_injOn (fun y => y⁻¹ * H.read (p*q)) ?_ ?_⟩
  · intro y hy
    obtain ⟨hy,hm⟩ := mem_filter.mp hy
    have hy' := (mem_invertible.mp hy).ne_zero
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hy') hn,mem_univ _⟩,?_⟩
    rintro ⟨b,hb,c,hc,hbc⟩
    have he : (E.prod H.read) (p*q) = (x,y) * (tag a i,b) * (tag a j,c) := by
      refine Prod.ext hpq ?_
      change H.read (p*q) = y * b * c
      rw [mul_assoc,hbc,mul_inv_cancel_left₀ hy']
    have hv : IsUnit ((E.prod H.read) p) :=
      Prod.isUnit_iff.mpr ⟨h₁,isUnit_iff_ne_zero.mpr (hu _ hp)⟩
    have hw : IsUnit ((E.prod H.read) q) :=
      Prod.isUnit_iff.mpr ⟨h₂,isUnit_iff_ne_zero.mpr (hu _ hq)⟩
    obtain ⟨⟨v,w⟩,hvw⟩ := offer_covered (f:=fun b => (tag a i,b))
      (g:=fun c => (tag a j,c)) hp hq hb hc hv hw he
    obtain ⟨hv,hw,ht⟩ := mem_products.mp hvw
    exact blank hm (stored hi hv) (stored hj hw) ht
  · exact fun _ _ _ _ he => inv_injective (mul_right_cancel₀ hn he)

end Erdos749.Reed
