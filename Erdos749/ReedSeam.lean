import Erdos749.ReedBoards

/-!
A finite seam. The full incoming modulus will be used to count the
incoming self sums. Here the two tests that involve the outgoing
panel are enforced simultaneously, without enumerating the old period.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {K : Type*} [Field K] [Fintype K] {s t h d e k l r M E : ℕ}
    (H : Place K h) {f : Word} {u v : Finset Word}

def twin (H : Place K h) (f : Word) (u : Finset Word) (B C : Finset K)
    (r : Word) (z : K) :=
  ((u ×ˢ u) ×ˢ (B ×ˢ C)).filter fun a =>
    a.1.1 * a.1.2 %ₘ f = r ∧ a.2.1 * a.2.2 = z * H.read (a.1.1 * a.1.2)

omit [Fintype K] in
lemma twins (hf : f.Monic) (hd : d + d ≤ f.natDegree) (hu : Packet u d k)
    (B C : Finset K) (r : Word) (z : K) :
    #(twin H f u B C r z) ≤
      2 ^ k * #(links B C (z * H.read (anchor f (d+d) r))) := by
  let G := (u ×ˢ u).filter fun a => a.1 * a.2 %ₘ f = r
  let W := links B C (z * H.read (anchor f (d+d) r))
  have hs : twin H f u B C r z ⊆ G ×ˢ W := by
    intro x hx
    obtain ⟨ha,hr,hz⟩ := mem_filter.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp ha
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hh := recognize hf ((hu.shape _ hx).mul (hu.shape _ hy)) hr hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp,hr⟩,mem_filter.mpr ⟨hq,by rwa [hh] at hz⟩⟩
  have hc := card_le_card hs
  rw [card_product] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (shore hf hd hu hu r))

variable {A : Finset (Label s)} {B : Finset (Label t)} {turn : Label t → K}
  {ε : ℝ} {S : Finset (Vertex (Label s) K)}

structure Seam (H : Place K h) (f : Word) (u v : Finset Word)
    (A : Finset (Label s)) (B : Finset (Label t)) (turn : Label t → K)
    (ε : ℝ) (M E : ℕ) (S : Finset (Vertex (Label s) K)) : Prop where
  inside : S ⊆ base K A
  cover : ∀ i ∈ A, ∀ j ∈ A, (#(holes S i j) : ℝ) < ε * ↑(Fintype.card K - 1)
  self : ∀ (a : Fin s → Word) (x : Word) (z : K),
    ∑ i ∈ A, ∑ j ∈ A, #(twin H f u (slice S i) (slice S j) (residue f x a a i j) z) ≤ E
  next : ∀ (a : Fin s → Word) (b : Fin t → Word) (x : Word) (z : K), z ≠ 0 →
    ∑ i ∈ A, ∑ j ∈ B,
      #(contacts H f u v (slice S i) (residue f x a b i j) (z * turn j)) ≤ M

theorem seam (he : 0 < ε) (hf : f.Monic) (hF : H.read f ≠ 0)
    (hd : d + d ≤ f.natDegree) (hw : d + e - f.natDegree + (d + e - f.natDegree) ≤ h)
    (hu : Packet u d k) (hv : Packet v e l) (hb : Spaced H (d + e - f.natDegree) r B turn)
    (pay : Budget K s t #A #B (d + e - f.natDegree) ε M E) :
    ∃ S, Seam H f u v A B turn ε (2 ^ k * (M + #A * (#B * #B * 2 ^ r)))
      (2 ^ k * edgePrice #A M E) S := by
  obtain ⟨S,hS⟩ := allocation H he hF hw hb pay
  refine ⟨S,hS.inside,hS.cover,?_,?_⟩
  · intro a x z
    have hp := hS.pairs _ (mem_image_of_mem _
      (mem_univ (α:=Code K s s) (readings H f x a a,z)))
    refine le_trans ?_ (Nat.mul_le_mul_left _ hp)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have ht := twins H hf hd hu (slice S i) (slice S j) (residue f x a a i j) z
    rw [offset_decode] at ht
    exact ht
  · intro a b x z hz
    have hp := hS.hits _ (mem_image_of_mem _
      (mem_univ (α:=Code K s t) (readings H f x a b,z)))
    exact (board H hf hF (by omega) hu hv a b (slice S) turn B hb.nz A x hz).trans
      (Nat.mul_le_mul_left _ hp)

end Erdos749.Reed
