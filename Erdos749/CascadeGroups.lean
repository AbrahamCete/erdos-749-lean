import Erdos749.CascadeRetain

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

namespace Level

variable (d : Level) {k l p : ℕ} [Fact p.Prime] {R : Row p}
    {X : Book} {τ : Deal} {x y : Link}

def Apart (k l : ℕ) (x y : Link) :=
  d.lead x.1 ≠ d.lead y.1 ∧ (k < 2*l → d.lead x.2 ≠ d.lead y.2)

lemma together (hl : l ≤ k) (hx : x ∈ d.links k l) (hy : y ∈ d.links k l)
    (he : Aligned l x y) (hn : ¬d.Apart k l x y) : d.names x = d.names y := by
  apply d.lead_eq hl hx hy he
  by_contra ht
  exact hn ⟨ht,fun hk hh => ht (d.c.near hl hk (d.labels hx) (d.labels hy)
    (d.aligned hl hx hy he) hh)⟩

lemma same_tail (hp : 2*d.A < p) (hx : x ∈ pairs (d.batch X τ) k l)
    (hy : y ∈ pairs (d.batch X τ) k l) (he : Same R k l x y)
    (hh : d.names x = d.names y) :
    Same R k l (d.tails τ k l x) (d.tails τ k l y) := by
  have hw (m : ℕ) (v : Word) (hv : v ∈ d.batch X τ m) :
      join d.A (d.lead v) (τ (m,d.lead v)+d.tail τ m v) = v := by
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    rw [← show d.tag v = τ (m,d.lead v)+d.tail τ m v from ht.2]
    exact (d.pool_info hv).2.2.symm
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
  apply cancel_shift hp d.apos (d.lead x.1) (d.lead x.2) (τ (k,d.lead x.1)) (τ (l,d.lead x.2))
  simp only [tails]
  rw [hw _ _ (mem_product.mp hx).1,hw _ _ (mem_product.mp hx).2,h₁,h₂,
    hw _ _ (mem_product.mp hy).1,hw _ _ (mem_product.mp hy).2]
  exact he

lemma group_bound (hp : 2*d.A < p) (hx : x ∈ pairs (d.batch X τ) k l)
    {S : Finset Link} (hs : S ⊆ fibre R k l (pairs (d.batch X τ) k l) x)
    (hn : ∀ y ∈ S, d.names x = d.names y) :
    S.card ≤ freq R X k l (d.tails τ k l x) := by
  apply card_le_card_of_injOn (d.tails τ k l)
  · intro y hy
    obtain ⟨hh,he⟩ := mem_filter.mp (hs hy)
    exact mem_filter.mpr ⟨d.tails_mem (d.pairs_info.mp hh).2,d.same_tail hp hx hh he (hn y hy)⟩
  · intro y hy z hz h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((hn _ hy).symm.trans (hn _ hz))
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp (hs hy)).1
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp (mem_filter.mp (hs hz)).1
    exact Prod.ext (d.tail_inj hy₁ hz₁ h₁ h₃) (d.tail_inj hy₂ hz₂ h₂ h₄)

lemma inactive (hp : 2*d.A < p) (hl : l < k) (ha : ¬d.c.Active k l)
    (hx : x ∈ pairs (d.batch X τ) k l) :
    freq R (d.batch X τ) k l x ≤ freq R X k l (d.tails τ k l x) := by
  apply d.group_bound hp hx (Subset.refl _)
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have hu := (d.pairs_info.mp hx).1
  have hv := (d.pairs_info.mp hy).1
  exact d.c.pinned hl ha (d.labels hu) (d.labels hv) (d.aligned hl.le hu hv he.1)

lemma diagonal (hp : 2*d.A < p) (hk : 2 ≤ k) (hx : x ∈ pairs (d.batch X τ) k k)
    {m : ℕ} (hm : ∀ y ∈ pairs X k k, freq R X k k y ≤ m) :
    freq R (d.batch X τ) k k x ≤ 2*m := by
  let S := fibre R k k (pairs (d.batch X τ) k k) x
  have he (y) (hy : y ∈ S) : d.names y ∈ ({d.names x,(d.names x).swap} : Finset Link) := by
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hu := (d.pairs_info.mp hx).1
    have hv := (d.pairs_info.mp hy).1
    rw [mem_insert,mem_singleton]
    exact d.c.diagonal hk (d.labels hv) (d.labels hu) (d.aligned le_rfl hv hu he.1.symm)
  apply le_trans (card_le_mul_card_image_of_maps_to he m ?_)
  · rw [mul_comm 2]
    exact Nat.mul_le_mul_left m ((card_insert_le _ _).trans (by simp))
  intro a _
  let T := S.filter fun y => d.names y = a
  change T.card ≤ m
  rcases T.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  obtain ⟨hy,hh⟩ := mem_filter.mp hy
  refine le_trans (d.group_bound hp hy ?_ ?_) (hm _ (d.tails_mem (d.pairs_info.mp hy).2))
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨hz,hh.symm.trans he⟩
  · intro z hz
    exact ha.trans (mem_filter.mp hz).2.symm

end Level

end Erdos749.Cascade
