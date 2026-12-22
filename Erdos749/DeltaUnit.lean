import Erdos749.DeltaPierce

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Bounded complementary arms on a cycle with a nearly unit
normalized size on each side. The two orientations of a mixed
sum have the same count. -/

variable {G : Type} [AddCommGroup G]

structure Arms (D E : Finset G) (C : ℕ) : Prop where
  cover : Covers E D
  mixed : Bound E D C
  left : Bound D D C
  right : Bound E E C

lemma Arms.mono {D E : Finset G} (h : Arms D E k) (hm : k ≤ m) : Arms D E m :=
  ⟨h.cover,fun z => (h.mixed z).trans hm,fun z => (h.left z).trans hm,
    fun z => (h.right z).trans hm⟩

omit [Fact p.Prime] in
lemma powers (hp : 2 ≤ p) : p^2+p+1 ≤ 8*p^4 := by
  nlinarith [show p^2 ≤ p^4 by exact Nat.pow_le_pow_right (by omega) (by decide)]

theorem pair (F : Frame p n) (W : Wheel p n) :
    Arms (ruler F W) (screen F W) (8*p^4) := by
  have hh := powers ((show 2 ≤ 5 by decide).trans F.hp)
  exact ⟨cover F W,fun z => (screen_mixed F W z).trans hh,
    fun z => (ruler_cap F W z).trans (by have := F.hp; omega),screen_cap F W⟩

theorem delta (hp : 5 ≤ p) (hn : 0 < n) (hl : 5*p^2 ≤ p^n) :
    ∃ D E : Finset (Circle p n), D.card ≤ p^n+1 ∧ E.card ≤ p^n+(p^n-1)/(p-1) ∧
      Covers E D ∧ Bound E D (p^2+p+1) ∧ Bound D D 2 ∧ Bound E E (8*p^4) ∧
      Arms D E (8*p^4) := by
  obtain ⟨F⟩ := frame hp hn hl
  obtain ⟨W⟩ := wheel p hn
  exact ⟨_,_,ruler_size F W,screen_size F W,cover F W,screen_mixed F W,
    ruler_cap F W,screen_cap F W,pair F W⟩

end Erdos749.Delta
