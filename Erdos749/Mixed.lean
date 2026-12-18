import Erdos749.SelfSum

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Packets

variable {p k : ℕ} [Fact p.Prime]

/-!
Interpolation excludes large mixed fibers. A bad monic coefficient vector
is determined by a target and a k-element subset of the old set, not by
the size of the interval containing the old set.
-/

def bad (D : Finset ℕ) (k : ℕ) (a : ZMod p) :=
  Finset.univ.filter fun c : Coeff p k => ∃ n, k ≤ ways D (graph (poly c a)) n

def witness (D S : Finset ℕ) (p k : ℕ) (z : ℕ × Finset ℕ) : Prop :=
  z ∈ range (2*p^2) ×ˢ D.powersetCard k ∧
  ∀ d ∈ z.2, d ≤ z.1 ∧ z.1-d ∈ S

omit [Fact p.Prime] in
lemma witness_exists {D S : Finset ℕ} (hD : D ⊆ range (p^2)) (hS : S ⊆ range (p^2))
    (hk : 0 < k) {n : ℕ} (h : k ≤ ways D S n) :
    ∃ z, witness D S p k z := by
  let T := solutions D S n
  have ht : T.Nonempty := card_pos.mp (hk.trans_le h)
  obtain ⟨x,hx⟩ := ht
  obtain ⟨⟨hx₁,hx₂⟩,he⟩ := mem_solutions.mp hx
  have hn : n < 2*p^2 := by
    have := mem_range.mp (hD hx₁)
    have := mem_range.mp (hS hx₂)
    omega
  have inj : Set.InjOn (fun q : Pair => q.1) ↑T := by
    intro x hx y hy hxy
    have := (mem_solutions.mp hx).2
    have := (mem_solutions.mp hy).2
    change x.1 = y.1 at hxy
    exact Prod.ext hxy (by omega)
  have hc : k ≤ (T.image Prod.fst).card := by rw [card_image_of_injOn inj]; exact h
  obtain ⟨U,hu,hc'⟩ := exists_subset_card_eq hc
  have hm (d : ℕ) (hd : d ∈ U) : d ∈ D ∧ d ≤ n ∧ n-d ∈ S := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hu hd)
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := mem_solutions.mp hy
    exact ⟨h₁, by omega, by rw [show n-y.1 = y.2 by omega]; exact h₂⟩
  exact ⟨(n,U), mem_product.mpr ⟨mem_range.mpr hn, mem_powersetCard.mpr
    ⟨fun d hd => (hm d hd).1,hc'⟩⟩, fun d hd => (hm d hd).2⟩

omit [Fact p.Prime] in
lemma common_witness {D S T : Finset ℕ} {z : ℕ × Finset ℕ}
    (h : witness D S p k z) (g : witness D T p k z) :
    k ≤ (S ∩ T).card := by
  have hc := (mem_powersetCard.mp (mem_product.mp h.1).2).2
  rw [← hc]
  refine card_le_card_of_injOn (fun d => z.1-d) ?_ ?_
  · intro d hd
    exact mem_inter.mpr ⟨(h.2 d hd).2,(g.2 d hd).2⟩
  · intro a ha b hb he
    have := (h.2 a ha).1
    have := (h.2 b hb).1
    dsimp at he
    omega

theorem bad_bound {D : Finset ℕ} (hD : D ⊆ range (p^2)) (hk : 0 < k)
    (a : ZMod p) : (bad D k a).card ≤ 2*p^2 * D.card.choose k := by
  have hw (c : Coeff p k) (hc : c ∈ bad D k a) :
      ∃ z, witness D (graph (poly c a)) p k z := by
    obtain ⟨_,hn⟩ := (mem_filter.mp hc).2
    exact witness_exists hD (graph_range _) hk hn
  choose! f hf using hw
  rw [← card_powersetCard, ← card_range (2*p^2), ← card_product]
  refine card_le_card_of_injOn f (fun c hc => (hf c hc).1) ?_
  intro c hc d hd he
  by_contra hcd
  have h := hf c hc
  rw [he] at h
  exact (small_overlap hk a hcd).not_ge (common_witness h (hf d hd))

end Erdos749.Packets
