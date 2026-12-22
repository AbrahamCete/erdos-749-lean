import Erdos749.ReedFibre

/-! Every pair of low words, not only a selected low representation of
each residue, has nearly complete high fibres. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {R : Type*} [CommRing R] [Fintype R] {K : Type*} [Field K] [Fintype K]
    {s t h m n : ℕ} {u v : Bed} {E : Word →+* R} {H : Place K h} {f : Word}
    {a : Fin s → R} {S : Finset (Vertex (Label s) K)} {x y : R}

structure Rider (E : Word →+* R) (u : Bed) (a : Fin s → R) (x : R)
    (i : Label s) (p : Word) : Prop where
  inside : i ∈ tags s
  good : p ∈ u
  unit : IsUnit x
  label : IsUnit (tag a i)
  value : x * tag a i = E p

theorem rider (hx : x ∈ listing E u a) : ∃ i p, Rider E u a x i p := by
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hx
  obtain ⟨hx,p,hp,_,_,hl,he⟩ := mem_offer.mp hh
  exact ⟨i,p,hi,hp,hx,hl,he⟩

lemma unstore {I C : Type*} {A : Finset I} {V : I → Finset C} {w : I → C → R}
    (hx : x ∈ store E u A V w) : ∃ i ∈ A, x ∈ offer E u (V i) (w i) :=
  mem_biUnion.mp hx

theorem project {z : R × K} (hz : z ∈ extension E H u a S) : z.1 ∈ listing E u a := by
  obtain ⟨i,hi,hh⟩ := unstore hz
  obtain ⟨hx,p,hp,_,_,hl,he⟩ := mem_offer.mp hh
  exact stored hi (mem_offer.mpr ⟨(Prod.isUnit_iff.mp hx).1,p,hp,(),mem_singleton_self _,
    (Prod.isUnit_iff.mp hl).1,congrArg Prod.fst he⟩)

theorem Rider.lift {i : Label s} {p : Word} {b : K} (r : Rider E u a x i p)
    (hp : H.read p ≠ 0) (hb : b ∈ slice S i) (hn : b ≠ 0) :
    (x,H.read p/b) ∈ extension E H u a S := by
  refine stored r.inside (mem_offer.mpr ⟨Prod.isUnit_iff.mpr ⟨r.unit,
    isUnit_iff_ne_zero.mpr (div_ne_zero hp hn)⟩,p,r.good,b,hb,
    Prod.isUnit_iff.mpr ⟨r.label,isUnit_iff_ne_zero.mpr hn⟩,?_⟩)
  exact Prod.ext r.value (div_mul_cancel₀ _ hn)

theorem per_pair {B : Finset (Label t)} {turn : Label t → K} {ε : ℝ}
    (hu : ∀ p ∈ u, H.read p ≠ 0) (hx : x ∈ listing E u a) (hy : y ∈ listing E u a)
    (W : Seam H f u v (tags s) B turn ε m n S) :
    (#(denied (extension E H u a S) x y) : ℝ) ≤ ε * #(invertible K) := by
  obtain ⟨i,p,hi⟩ := rider hx
  obtain ⟨j,q,hj⟩ := rider hy
  have hp := hu p hi.good
  have hq := hu q hj.good
  have hn := mul_ne_zero hp hq
  rw [field_volume]
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun z => z⁻¹ * (H.read p * H.read q)) ?_ ?_)) (W.cover _ hi.inside _ hj.inside).le
  · intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    have hz' := (mem_invertible.mp hz).ne_zero
    have hh := mul_ne_zero (inv_ne_zero hz') hn
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hh,mem_univ _⟩,?_⟩
    rintro ⟨b,hb',c,hc',he⟩
    have hh' : b*c ≠ 0 := he.symm ▸ hh
    have hu := left_ne_zero_of_mul hh'
    have hv := right_ne_zero_of_mul hh'
    refine hb ⟨_,_,hi.lift hp hb' hu,hj.lift hq hc' hv,?_⟩
    rw [div_mul_div_comm,he]
    field_simp
  · exact fun _ _ _ _ he => inv_injective (mul_right_cancel₀ hn he)

end Erdos749.Reed
