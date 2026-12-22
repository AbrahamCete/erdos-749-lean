import Erdos749.ReedStation
import Erdos749.ReedHarvest

/-! The two rows as *sets*, without representation multiplicity from labels. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {R : Type*} [CommRing R] [Fintype R] {K : Type*} [Field K] [Fintype K]
    {f : Word} {h s t d e k l : ℕ} {u v : Finset Word}
    {E : Word →+* R} (H : Place K h)

/-- An unextended row: one unit divisor per label. -/
def listing (E : Word →+* R) (u : Finset Word) (a : Fin s → R) :=
  store E u (tags s) (fun _ => ({()} : Finset Unit)) (fun i _ => tag a i)

/-- A high extension with a whole list of possible high divisors. -/
def extension (E : Word →+* R) (H : Place K h) (u : Finset Word) (a : Fin s → R)
    (S : Finset (Vertex (Label s) K)) :=
  store (E.prod H.read) u (tags s) (slice S) (fun i b => (tag a i,b))

lemma sale_inside {C I : Type*} (A : Finset I) (B : I → Finset C) (g : I → C → R) :
    store E u A B g ⊆ invertible R := by
  intro x hx
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp h).1

lemma listing_cap (D : Station E f) (hd : d + d ≤ f.natDegree) (hu : Packet u d k)
    (a : Fin s → R) (z : R) :
    #(products (listing E u a) (listing E u a) z) ≤ #(tags s) * (#(tags s) * 2^k) := by
  obtain ⟨a',b',x,h⟩ := D.locate a a z
  unfold listing
  refine (quote ..).trans ?_
  rw [← Nat.nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [← Nat.nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
    (shore D.monic hd hu hu (residue f x a' b' i j))
  · intro p hp
    obtain ⟨hh,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp hh).1,h i j _ he⟩
  · exact fun _ _ _ _ he => Prod.ext he (Subsingleton.elim _ _)

omit [Fintype R] [Fintype K] in
lemma first_tag (b : Fin t → R × K) (j : Label t) :
    (tag b j).1 = tag (Prod.fst ∘ b) j := by
  exact map_sum (RingHom.fst R K) b j

omit [Fintype R] [Fintype K] in
lemma second_tag (b : Fin t → R × K) (j : Label t) :
    (tag b j).2 = tag (Prod.snd ∘ b) j := by
  exact map_sum (RingHom.snd R K) b j

variable {A : Finset (Label s)} {B : Finset (Label t)} {turn : Label t → K}
  {ε : ℝ} {M P : ℕ} {S : Finset (Vertex (Label s) K)}

lemma self_cap (D : Station E f)
    (W : Seam H f u v (tags s) B turn ε M P S) (a : Fin s → R)
    {z : R × K} (hz : z ∈ invertible (R × K)) :
    #(products (extension E H u a S) (extension E H u a S) z) ≤ P := by
  obtain ⟨a',x,h⟩ := D.locate_self a z.1
  have hn := (Prod.isUnit_iff.mp (mem_invertible.mp hz)).2.ne_zero
  unfold extension
  refine (quote ..).trans (le_trans ?_ (W.self a' x z.2⁻¹))
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => card_le_card ?_
  intro p hp
  obtain ⟨hm,he⟩ := charge hp
  refine mem_filter.mpr ⟨hm,h i j _ (congrArg Prod.fst he),?_⟩
  have hy : H.read (p.1.1 * p.1.2) = z.2 * p.2.1 * p.2.2 := congrArg Prod.snd he
  rw [hy,mul_assoc,inv_mul_cancel_left₀ hn]

lemma next_cap (D : Station E f) (a : Fin s → R) (b : Fin t → R × K)
    (W : Seam H f u v (tags s) (tags t) (fun j => (tag b j).2⁻¹) ε M P S)
    (hn : ∀ j ∈ tags t, (tag b j).2 ≠ 0)
    {z : R × K} (hz : z ∈ invertible (R × K)) :
    #(products (extension E H u a S) (listing (E.prod H.read) v b) z) ≤ M := by
  obtain ⟨a',b',x,h⟩ := D.locate a (Prod.fst ∘ b) z.1
  have hz' := (Prod.isUnit_iff.mp (mem_invertible.mp hz)).2.ne_zero
  unfold extension listing
  refine (quote ..).trans (le_trans ?_ (W.next a' b' x _ (inv_ne_zero hz')))
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  refine card_le_card_of_injOn (fun p => (p.1,p.2.1)) ?_ ?_
  · intro p hp
    obtain ⟨hm,he⟩ := charge hp
    obtain ⟨hh,hp⟩ := mem_product.mp hm
    have hy : H.read (p.1.1 * p.1.2) = z.2 * p.2.1 * (tag b j).2 := congrArg Prod.snd he
    have hl : E (p.1.1 * p.1.2) = z.1 * tag a i * (tag b j).1 := congrArg Prod.fst he
    rw [first_tag] at hl
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hh,(mem_product.mp hp).1⟩,h i j _ hl,?_⟩
    change z.2⁻¹ * (tag b j).2⁻¹ * H.read (p.1.1 * p.1.2) = p.2.1
    rw [hy]
    have := hn j hj
    field_simp
  · intro x _ y _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (Prod.ext he.2 (Subsingleton.elim _ _))

end Erdos749.Reed
