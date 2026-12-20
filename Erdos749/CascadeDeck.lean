import Erdos749.CascadeBase

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! The two clocks never have to agree on a random translation.
A coordinate is indexed by the pair (shell, primary word). -/

abbrev Key := ℕ × Word
abbrev Deal := Key → Word

open Function (update update_self update_of_ne)

namespace Level
variable (d : Level) {k N : ℕ} {u : Word} {τ : Deal} {a : Key}

def keys (N : ℕ) :=
  (range (N+1)).biUnion fun k => (d.c.words k).image (fun u => (k,u))

def slots (a : Key) := box a.1 d.B
def deck (N : ℕ) : Finset Deal :=
  (univ : Finset ((a : ↥(d.keys N)) → ↥(d.slots a.val))).image
    (fun f a => if h : a ∈ d.keys N then (f ⟨a,h⟩).val else 0)

lemma mem_keys (hk : k ≤ N) (hu : d.lead u ∈ d.c.words k) :
    (k,d.lead u) ∈ d.keys N :=
  mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_image.mpr ⟨_,hu,rfl⟩⟩

lemma mem_deck : τ ∈ d.deck N ↔
    (∀ a ∈ d.keys N, τ a ∈ d.slots a) ∧ (∀ a ∉ d.keys N, τ a = 0) := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact ⟨fun a ha => by simp [ha],fun a ha => by simp [ha]⟩
  · rintro ⟨h,h'⟩
    refine mem_image.mpr ⟨fun a => ⟨τ a.val,h _ a.property⟩,mem_univ _,?_⟩
    funext a
    by_cases ha : a ∈ d.keys N
    · simp [ha]
    · simp [ha,h' a ha]

lemma deck_nonempty (N : ℕ) : (d.deck N).Nonempty := by
  refine ⟨fun _ => 0,d.mem_deck.mpr ⟨fun _ _ => mem_box.mpr ?_,fun _ _ => rfl⟩⟩
  exact ⟨fun _ _ => d.bpos,fun _ _ => rfl⟩

lemma slot (hτ : τ ∈ d.deck N) (hk : k ≤ N) (hu : u ∈ d.c.words k) :
    Short k d.B (τ (k,u)) := by
  exact mem_box.mp ((d.mem_deck.mp hτ).1 _
    (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_image.mpr ⟨_,hu,rfl⟩⟩))

lemma changed (ha : a ∈ d.keys N) (hτ : τ ∈ d.deck N) (hu : u ∈ d.slots a) :
    update τ a u ∈ d.deck N := by
  obtain ⟨h,h'⟩ := d.mem_deck.mp hτ
  apply d.mem_deck.mpr
  constructor
  · intro b hb
    by_cases hh : b = a
    · subst b; rw [update_self]; exact hu
    · rw [update_of_ne hh]; exact h _ hb
  · intro b hb
    rw [update_of_ne (by rintro rfl; contradiction : b ≠ a)]
    exact h' _ hb

lemma resample (ha : a ∈ d.keys N) (f : Deal → ℕ) :
    (∑ τ ∈ d.deck N, f τ)*(d.slots a).card =
      ∑ τ ∈ d.deck N, ∑ u ∈ d.slots a, f (update τ a u) := by
  let S := d.deck N ×ˢ d.slots a
  let m := fun t : Deal × Word => (update t.1 a t.2,t.1 a)
  have he (t) (ht : t ∈ S) : m t ∈ S := by
    obtain ⟨ht,hu⟩ := mem_product.mp ht
    exact mem_product.mpr ⟨d.changed ha ht hu,(d.mem_deck.mp ht).1 _ ha⟩
  have hh (t) (_ : t ∈ S) : m (m t) = t := by simp [m]
  calc
    _ = ∑ t ∈ S, f t.1 := by
      rw [Finset.sum_mul,sum_product]
      exact sum_congr rfl fun _ _ => by simp [mul_comm]
    _ = ∑ t ∈ S, f (m t).1 := by
      exact sum_bij' (fun t _ => m t) (fun t _ => m t) he he hh hh
        (fun t ht => by rw [hh t ht])
    _ = _ := sum_product _ _ _

lemma resample_pair {b : Key} (ha : a ∈ d.keys N) (hb : b ∈ d.keys N) (f : Deal → ℕ) :
    (∑ τ ∈ d.deck N, f τ)*((d.slots a).card*(d.slots b).card) =
      ∑ τ ∈ d.deck N, ∑ t ∈ d.slots a ×ˢ d.slots b, f (update (update τ a t.1) b t.2) := by
  rw [mul_comm (d.slots a).card,← mul_assoc,d.resample hb,d.resample ha]
  exact sum_congr rfl fun _ _ => by rw [sum_product]

end Level

end Erdos749.Cascade
