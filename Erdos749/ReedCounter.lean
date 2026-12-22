import Erdos749.ReedFactor

/-!
Pass from labelled polynomial solutions to actual subsets of a finite
unit group. Different labels may describe the same physical word.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {R C D I J : Type*} [CommRing R] [Fintype R]

def products (U V : Finset R) (z : R) :=
  (U ×ˢ V).filter fun a => a.1 * a.2 = z

def offer (E : Word →+* R) (u : Finset Word) (B : Finset C) (f : C → R) :=
  (invertible R).filter fun x => ∃ p ∈ u, ∃ b ∈ B, IsUnit (f b) ∧ x * f b = E p

def store (E : Word →+* R) (u : Finset Word) (A : Finset I)
    (B : I → Finset C) (f : I → C → R) := A.biUnion fun i => offer E u (B i) (f i)

def bills (E : Word →+* R) (u v : Finset Word) (B : Finset C) (B' : Finset D)
    (f : C → R) (g : D → R) (z : R) :=
  ((u ×ˢ v) ×ˢ (B ×ˢ B')).filter fun a =>
    E (a.1.1 * a.1.2) = z * f a.2.1 * g a.2.2

variable {E : Word →+* R} {u v : Finset Word} {B : Finset C} {B' : Finset D}
    {f : C → R} {g : D → R} {x y z : R}

omit [Fintype R] in
@[simp] theorem mem_products {U V : Finset R} :
    (x,y) ∈ products U V z ↔ x ∈ U ∧ y ∈ V ∧ x*y = z := by
  simp [products,and_assoc]

@[simp] lemma mem_offer :
    x ∈ offer E u B f ↔ IsUnit x ∧ ∃ p ∈ u, ∃ b ∈ B, IsUnit (f b) ∧ x * f b = E p := by
  simp [offer]

omit [Fintype R] in
lemma charge {p : (Word × Word) × (C × D)} (h : p ∈ bills E u v B B' f g z) :
    p ∈ (u ×ˢ v) ×ˢ (B ×ˢ B') ∧ E (p.1.1 * p.1.2) = z * f p.2.1 * g p.2.2 :=
  mem_filter.mp h

lemma stored {q : Finset I} {V : I → Finset C} {w : I → C → R} {i : I} (hi : i ∈ q)
    (hx : x ∈ offer E u (V i) (w i)) : x ∈ store E u q V w :=
  mem_biUnion.mpr ⟨i,hi,hx⟩

lemma tally :
    #(products (offer E u B f) (offer E v B' g) z) ≤ #(bills E u v B B' f g z) := by
  let T := products (offer E u B f) (offer E v B' g) z
  have he (a : T) : ∃ t ∈ bills E u v B B' f g z,
      IsUnit (f t.2.1) ∧ IsUnit (g t.2.2) ∧
      a.val.1 * f t.2.1 = E t.1.1 ∧ a.val.2 * g t.2.2 = E t.1.2 := by
    obtain ⟨hx,hy,hz⟩ := mem_products.mp a.property
    obtain ⟨_,p,hp,b,hb,hb',h⟩ := mem_offer.mp hx
    obtain ⟨_,q,hq,c,hc,hc',h'⟩ := mem_offer.mp hy
    refine ⟨((p,q),(b,c)),mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp,hq⟩,
      mem_product.mpr ⟨hb,hc⟩⟩,?_⟩,hb',hc',h,h'⟩
    simp only [map_mul,← h,← h',← hz]
    ring
  choose t ht ht₁ ht₂ ha hb using he
  let k : T → bills E u v B B' f g z := fun a => ⟨t a,ht a⟩
  have hk : Function.Injective k := by
    intro a b h
    have hc : t a = t b := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext
    · exact (ht₁ a).mul_right_cancel (by rw [ha a,hc,ha b])
    · exact (ht₂ a).mul_right_cancel (by rw [hb a,hc,hb b])
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective k hk

theorem quote (E : Word →+* R) (u v : Finset Word) (A : Finset I) (A' : Finset J)
    (B : I → Finset C) (B' : J → Finset D) (f : I → C → R) (g : J → D → R) (z : R) :
    #(products (store E u A B f) (store E v A' B' g) z) ≤
      ∑ i ∈ A, ∑ j ∈ A', #(bills E u v (B i) (B' j) (f i) (g j) z) := by
  let H (i : I) (j : J) := products (offer E u (B i) (f i)) (offer E v (B' j) (g j)) z
  have hs : products (store E u A B f) (store E v A' B' g) z ⊆
      A.biUnion fun i => A'.biUnion (H i) := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hu,hv,he⟩ := mem_products.mp hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hu
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_products.mpr ⟨hx,hy,he⟩⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun j _ => tally)))

lemma offer_covered {p q : Word} {b : C} {c : D}
    (hp : p ∈ u) (hq : q ∈ v) (hb : b ∈ B) (hc : c ∈ B')
    (hu : IsUnit (E p)) (hv : IsUnit (E q)) (he : E (p * q) = z * f b * g c) :
    (products (offer E u B f) (offer E v B' g) z).Nonempty := by
  have hh : IsUnit (z * f b * g c) := by rw [← he,map_mul]; exact hu.mul hv
  obtain ⟨h,hc'⟩ := IsUnit.mul_iff.mp hh
  have hb' := (IsUnit.mul_iff.mp h).2
  obtain ⟨x,hx⟩ := (Units.mulRight hb'.unit).surjective (E p)
  obtain ⟨y,hy⟩ := (Units.mulRight hc'.unit).surjective (E q)
  change x * f b = E p at hx
  change y * g c = E q at hy
  have h₁ : IsUnit x := (IsUnit.mul_iff.mp (hx.symm ▸ hu)).1
  have h₂ : IsUnit y := (IsUnit.mul_iff.mp (hy.symm ▸ hv)).1
  refine ⟨(x,y),mem_products.mpr ⟨mem_offer.mpr ⟨h₁,p,hp,b,hb,hb',hx⟩,
    mem_offer.mpr ⟨h₂,q,hq,c,hc,hc',hy⟩,?_⟩⟩
  apply hc'.mul_right_cancel
  apply hb'.mul_right_cancel
  rw [map_mul,← hx,← hy] at he
  convert he using 1 <;> ring

end Erdos749.Reed
