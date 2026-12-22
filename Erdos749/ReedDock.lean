import Erdos749.ReedSplit

/-! One affine-subspace test per high word determines the *whole*
polynomial product. The divisor cost multiplies the number of successful
tests, not the number of possible corrections. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {K : Type*} [Field K] {h w : ℕ} (H : Place K h)

/-- An affine copy of a short polynomial space. -/
def flat (H : Place K h) (w : ℕ) (u v : K) : Finset K :=
  (H.span w).image fun t => u + v * t

lemma mem_flat {u v z : K} : z ∈ flat H w u v ↔
    ∃ c ∈ box w, u + v * H.read c = z := by
  simp [flat, Place.span]

lemma card_flat (hw : w ≤ h) (u v : K) : #(flat H w u v) ≤ 2 ^ w :=
  card_image_le.trans (H.card_span hw).le

variable {f r p q : Word} {d e k l m : ℕ} {s t : Finset Word}

theorem receipt (hf : f.Monic) (hp : p.IsMonicOfDegree m)
    (hr : p %ₘ f = r) (z : K) :
    z * H.read p ∈ flat H (m - f.natDegree)
      (z * H.read (anchor f m r)) (z * H.read f) := by
  obtain ⟨c,hc,he⟩ := correct hf hp hr
  refine (mem_flat H).mpr ⟨c,hc,?_⟩
  rw [he, map_add, map_mul, mul_add, mul_assoc]

/-- At fixed labels and target, use the inverse of the high digit from the
outgoing word. Here `z` is the reciprocal of the specified high product. -/
def contacts (H : Place K h) (f : Word) (s t : Finset Word) (b : Finset K)
    (r : Word) (z : K) : Finset ((Word × Word) × K) :=
  ((s ×ˢ t) ×ˢ b).filter fun a =>
    (a.1.1 * a.1.2) %ₘ f = r ∧ z * H.read (a.1.1 * a.1.2) = a.2

theorem single (hf : f.Monic) (hF : H.read f ≠ 0) (hw : d + e - f.natDegree ≤ h)
    (hs : Packet s d k) (ht : Packet t e l)
    (b : Finset K) (r : Word) {z : K} (hz : z ≠ 0) (u : K) :
    #((contacts H f s t b r z).filter (fun a => a.2 = u)) ≤ 2 ^ k := by
  let c := contacts H f s t b r z
  let a := c.filter (fun x => x.2 = u)
  have read (x : (Word × Word) × K) (hx : x ∈ a) :
      x.1 ∈ s ×ˢ t ∧ (x.1.1 * x.1.2).IsMonicOfDegree (d+e) ∧
      (x.1.1 * x.1.2) %ₘ f = r ∧ z * H.read (x.1.1 * x.1.2) = u := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₃,h₄⟩ := mem_filter.mp h₁
    have h₅ := (mem_product.mp h₁).1
    have h₆ := mem_product.mp h₅
    exact ⟨h₅, (hs.shape _ h₆.1).mul (ht.shape _ h₆.2), h₃, h₄.trans h₂⟩
  change #a ≤ _
  by_cases hn : a.Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨_,hmp,hrp,hzp⟩ := read p hp
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
      (hs.pairs ht (p.1.1 * p.1.2))
    · intro x hx
      obtain ⟨hx',hm,hr,hz'⟩ := read x hx
      exact mem_filter.mpr ⟨hx', reconstruct H hf hF hw hm hmp (hr.trans hrp.symm)
        (mul_left_cancel₀ hz (hz'.trans hzp.symm))⟩
    · intro x hx y hy he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem dock (hf : f.Monic) (hF : H.read f ≠ 0) (hw : d + e - f.natDegree ≤ h)
    (hs : Packet s d k) (ht : Packet t e l)
    (b : Finset K) (r : Word) {z : K} (hz : z ≠ 0) :
    #(contacts H f s t b r z) ≤
      2 ^ k * #(b ∩ flat H (d + e - f.natDegree)
        (z * H.read (anchor f (d+e) r)) (z * H.read f)) := by
  refine card_le_mul_card_image_of_maps_to (f:=Prod.snd) ?_ _
    (fun u _ => single H hf hF hw hs ht b r hz u)
  intro x hx
  obtain ⟨hm,hr,hz'⟩ := mem_filter.mp hx
  obtain ⟨hm,hb⟩ := mem_product.mp hm
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  exact mem_inter.mpr ⟨hb, hz' ▸ receipt H hf ((hs.shape _ hp).mul (ht.shape _ hq)) hr z⟩

/-- At full width, no affine correction is needed. -/
theorem shore (hf : f.Monic) (hd : d + e ≤ f.natDegree)
    (hs : Packet s d k) (ht : Packet t e l) (r : Word) :
    #((s ×ˢ t).filter fun p => (p.1 * p.2) %ₘ f = r) ≤ 2 ^ k := by
  refine le_trans (card_le_card ?_) (hs.pairs ht (anchor f (d+e) r))
  intro x hx
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  exact mem_filter.mpr ⟨hm, recognize hf ((hs.shape _ hp).mul (ht.shape _ hq)) hr hd⟩

end Erdos749.Reed
