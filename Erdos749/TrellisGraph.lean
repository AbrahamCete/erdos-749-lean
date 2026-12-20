import Erdos749.TrellisSelf

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped Pointwise
open Submodule Module
variable {K Y V : Type} [Field K] {d : ℕ}
variable [AddCommGroup V] [Module K V]

abbrev Vec (K : Type) (d : ℕ) := Fin d → K

abbrev Plane (K : Type) (d : ℕ) := Vec K d × Vec K d

def point (x : Vec K d) : Plane K d := (x, curve x)

lemma point_injective : Function.Injective (point (K := K) (d := d)) :=
  fun _ _ h => congrArg Prod.fst h

def affineOn (K : Type) [Field K] [Module K V] (f : Y → V) :
    ((V →ₗ[K] K) × K) →ₗ[K] (Y → K) where
  toFun p := fun a => p.1 (f a) + p.2
  map_add' p q := by ext; simp; abel
  map_smul' c p := by ext; simp [mul_add]

theorem incidence [Fintype Y] [FiniteDimensional K V] (hd : finrank K V ≤ d)
    (z : Plane K d) (L : V →ₗ[K] Plane K d)
    (X : Y → Vec K d) (hX : Function.Injective X)
    (h : ∀ a, ∃ t, point (X a) = L t + z) :
    Fintype.card Y ≤ limit d := by
  choose t ht using h
  let R := LinearMap.range (affineOn K t)
  have f : ∀ u : Plane K d →ₗ[K] K, (fun a => u (point (X a))) ∈ R := by
    intro u
    refine ⟨(u.comp L, u z), ?_⟩
    ext a
    rw [ht, map_add]
    rfl
  let x := fun i a => X a i
  have hr : right x (chart x) d ≤ R := by
    apply sup_le
    · apply sup_le
      · apply Submodule.one_le.mpr
        exact ⟨(0, 1), by ext; simp [affineOn]⟩
      · apply span_le.mpr
        rintro _ ⟨i, _, rfl⟩
        exact f ((LinearMap.proj i).comp (LinearMap.fst K (Vec K d) (Vec K d)))
    · apply span_le.mpr
      rintro _ ⟨j, _, rfl⟩
      have hh : chart x j = fun a => (point (X a)).2 j := by
        ext a
        simp [point, curve, chart, x]
      rw [hh]
      exact f ((LinearMap.proj j).comp (LinearMap.snd K (Vec K d) (Vec K d)))
  apply flat (x := x) (fun _ _ he => hX (funext he))
  refine (Submodule.finrank_mono hr).trans ((LinearMap.finrank_range_le _).trans ?_)
  simpa [Module.finrank_prod, Module.finrank_linearMap] using Nat.add_le_add_right hd 1

lemma point_cap [Fintype Y] (h2 : (2 : K) ≠ 0) (z : Plane K d) (X X' : Y → Vec K d)
    (hX : Function.Injective X) (h : ∀ a, point (X a) + point (X' a) = z) :
    Fintype.card Y ≤ limit d := by
  let x := fun i a => X a i
  let y := fun i a => X' a i
  apply self (x := x) (y := y) h2 (fun _ _ he => hX (funext he)) z.1 z.2
  · intro i
    ext a
    exact congrArg (fun t => t.1 i) (h a)
  · intro i
    ext a
    simpa [point, chart, curve, x, y] using congrArg (fun t => t.2 i) (h a)


variable [Fintype K]

def graph (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset (Plane K d) :=
  univ.image point

lemma mem_graph {a : Plane K d} :
    a ∈ graph K d ↔ ∃ x, point x = a := by simp [graph]

lemma graph_card :
    (graph K d).card = Fintype.card K ^ d := by
  rw [graph, card_image_of_injective _ point_injective, card_univ]
  exact Fintype.card_pi_const K d

/-- Uniform in the field, the translation, and the flat. -/
theorem graph_flat [FiniteDimensional K V] (hd : finrank K V ≤ d)
    (z : Plane K d) (L : V →ₗ[K] Plane K d) :
    #{a ∈ graph K d | ∃ t, a = L t + z} ≤ limit d := by
  let W := (graph K d).filter fun a => ∃ t, a = L t + z
  have hw (a : W) := mem_graph.mp (mem_filter.mp a.property).1
  choose X hX using hw
  change W.card ≤ _
  rw [← Fintype.card_coe]
  apply incidence hd z L X
  · intro a b hab
    apply Subtype.ext
    rw [← hX, ← hX, hab]
  · intro a
    rw [hX]
    exact (mem_filter.mp a.property).2

/-- Ordered self cap, equivalently a mixed cap between any two translates. -/
theorem graph_sum (h2 : (2 : K) ≠ 0) (z : Plane K d) :
    #{a ∈ graph K d | z - a ∈ graph K d} ≤ limit d := by
  let W := (graph K d).filter fun a => z - a ∈ graph K d
  have hw (a : W) := mem_graph.mp (mem_filter.mp a.property).1
  have hw' (a : W) := mem_graph.mp (mem_filter.mp a.property).2
  choose X hX using hw
  choose X' hX' using hw'
  change W.card ≤ _
  rw [← Fintype.card_coe]
  apply point_cap h2 z X X'
  · intro a b hab
    apply Subtype.ext
    rw [← hX, ← hX, hab]
  · intro a
    rw [hX, hX', add_sub_cancel]

end Erdos749.Trellis
