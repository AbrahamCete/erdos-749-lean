import Erdos749.TrapParabola

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Packets.Clusters

variable {h K : ℕ} {f φ : ℕ → ℕ}

/-!
The obstruction is generic in the compact space of capped sets.
A single meagre exceptional set works even for the uncountable
family of all B with lower density of B+B positive.
-/

open Lift

def eighth (j : ℕ) (G : Finset ℕ) :=
  ∃ X > j, ∃ E ⊆ G, E ⊆ range X ∧ support E ⊆ range X ∧ X ≤ 8*(support E).card

lemma eighth_possible (hc : 4 ≤ c) (j : ℕ) : extendible c (eighth j) := by
  intro N F hf h
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (8+j+N)
  let _ : Fact p.Prime := ⟨hp'⟩
  obtain ⟨S⟩ := slopes_exist (by omega : 7 < p)
  obtain ⟨a,ha,_⟩ := S.cover 0 0
  let V := scatter a N
  let H := 2*p^2 + 2*N
  have hv : V ⊆ range H := fun _ hx => mem_range.mpr (scatter_range a hx).2
  have hm : ∀ x ∈ V, 2*N ≤ x := fun _ hx => (scatter_range a hx).1
  have hh : ∀ n : ℕ, ways V V n ≤ 2 :=
    ways_translates (trace_bound (S.regular a ha a ha)) _ _
  have hx : V.card^2+V.card ≤ 2*(support V).card := support_gain hh
  have he : V.card = p := scatter_card _ _
  rw [he] at hx
  refine ⟨F ∪ V,freeze_eq hf subset_union_left ?_,
    ways_separated hc hf hm h hh (scatter_cross hf (by omega) a),
    2*H,?_,V,subset_union_right,hv.trans (range_mono (by omega)),support_range hv,?_⟩
  · intro x hx' h'
    exact (mem_union.mp hx').resolve_right (fun hi => by have := hm _ hi; omega)
  · unfold H
    nlinarith
  · unfold H
    omega

lemma eighth_works {x : Space c} (he : eighth j G) (hg : (G : Set ℕ) ⊆ sequence x) :
    ∃ X > j, (1:ℝ)/8 ≤ (sequence x + sequence x).partialDensity Set.univ X := by
  obtain ⟨X,hx,E,h₁,_,hs,hh⟩ := he
  have hu : support E ⊆ box (sequence x + sequence x) X := by
    intro n hn
    obtain ⟨a,ha,b,hb,he⟩ := mem_support.mp hn
    exact mem_box.mpr ⟨mem_range.mp (hs hn),
      Set.mem_add.mpr ⟨a,hg (h₁ ha),b,hg (h₁ hb),he⟩⟩
  have ht := hh.trans (Nat.mul_le_mul_left 8 (card_le_card hu))
  have hl : 0 < (X:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hx)
  refine ⟨X,hx,?_⟩
  rw [partial_eq,le_div_iff₀ hl]
  have hw : (X:ℝ) ≤ 8 * preCount (sequence x + sequence x) X := by
    unfold preCount
    exact_mod_cast ht
  linarith

theorem generic_eighth (hc : 4 ≤ c) :
    ∀ᶠ x in _root_.residual (Space c), ∃ᶠ X in atTop,
      (1:ℝ)/8 ≤ (sequence x + sequence x).partialDensity Set.univ X := by
  refine (generic (eighth_possible hc)).mono ?_
  intro x hx
  apply frequently_atTop.mpr
  intro j
  obtain ⟨G,he,hg⟩ := hx j
  obtain ⟨X,hX,hu⟩ := eighth_works (x := x) he hg
  exact ⟨X,hX.le,hu⟩

theorem generic_test (hc : 4 ≤ c) (φ : ℕ → ℕ) :
    ∀ᶠ x in _root_.residual (Space c),
      (∃ᶠ X in atTop, (1:ℝ)/8 ≤ (sequence x + sequence x).partialDensity Set.univ X) ∧
      desired φ (sequence x) ∧
      (∀ B : Set ℕ, 0 < (B+B).lowerDensity → signal (sequence x) B) := by
  refine ((generic_eighth hc).and ((generic_desired hc φ).and (generic_push hc))).mono ?_
  exact fun _ h => ⟨h.1,h.2.1,fun _ hb => signal_of_push h.2.2 (rich hb)⟩

theorem meagre (hc : 4 ≤ c) :
    IsMeagre {x : Space c | ∃ B : Set ℕ, 0 < (B+B).lowerDensity ∧
      ∃ k, compatible (sequence x) B k} := by
  refine mem_of_superset (generic_desired hc id) ?_
  rintro x hx ⟨B,hb,k,hk⟩
  exact hb.ne' (hx.zero hk)

theorem at_four (φ : ℕ → ℕ) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧
      (∃ᶠ X in atTop, (1:ℝ)/8 ≤ (D+D).partialDensity Set.univ X) ∧ desired φ D ∧
      ∀ B : Set ℕ, 0 < (B+B).lowerDensity → ∃ᶠ n in atTop, n < 2^(1024*(mixed D B n)^2) := by
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (generic_test (le_refl 4) φ)).nonempty
  exact ⟨sequence x,x.property,hx⟩

end Erdos749.Trap
