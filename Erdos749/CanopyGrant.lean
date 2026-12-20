import Erdos749.CanopyRisk

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}

variable {B : Finset (Address p)} {G : Finset (Shell c)}

def world (G : Finset (Shell c)) (p : ℕ) [Fact p.Prime] : Finset (Address p) :=
  G.biUnion fun S => ({S.n} ×ˢ S.active ×ˢ words p S.n) ×ˢ range S.n

lemma full (hs : S ∈ G) : Loaded (world G p) S := by
  intro j hj x q hq
  obtain ⟨he, hi⟩ := Shell.cells_iff.mp hq
  refine mem_biUnion.mpr ⟨S, hs, mem_product.mpr ⟨?_, mem_range.mpr (Shell.band_end hj hi)⟩⟩
  rw [he]
  exact mem_product.mpr ⟨mem_singleton_self _, mem_product.mpr ⟨hj, S.row_bound _ _⟩⟩

def Safe (G : Finset (Shell c)) (g : ℕ → ZMod p) (f : Table p) :=
  ∀ T ∈ G, ∀ S ∈ G, T.n ≤ S.n → ∀ t : Tape p, ∀ W ⊆ words p T.n,
    Fixed W (target T S g f t) → W.card ≤ c.cap

lemma safe_of_clear (hc : Curve c.limit g) (hp : ReadyPrime c p)
    (hf : f ∈ stock B) (ha : f ∉ G.biUnion (alarm G g B)) : Safe G g f := by
  intro T ht S hs hn t W hw he
  rcases path hn with hh | hh
  · exact (hh.count hc hp.hp hw he).trans (Nat.le_mul_of_pos_right _ (by
      unfold Config.trials; have := c.hp; omega))
  · have h := watched hh
    have hu : f ∉ conflict T S (watch T S) g B c.trials :=
      fun h' => ha (mem_biUnion.mpr ⟨S, hs, mem_biUnion.mpr
        ⟨T, mem_filter.mpr ⟨ht,hh⟩, h'⟩⟩)
    apply count_bind (h.prefix_count hc hp.hp he)
    intro V hv hf'
    exact clear h hf hu ⟨hv.trans hw, hf'⟩ (he.subset hv)

/-- One finite table makes every pair of shells good simultaneously. -/
theorem grant (hc : Curve c.limit g) (hp : ReadyPrime c p) (hn : ∀ S ∈ G, c.M ≤ S.n) :
    ∃ f, Safe G g f := by
  let B := world G p
  have he := Orchard.geometric (k := 0) (f := Shell.n)
    (show Function.Injective (Shell.n (c := c)) from fun _ _ h => Shell.inj h)
    (B := alarm G g B) (U := G) (fun _ _ => Nat.zero_le _)
    (fun S hs => alarm_size hc hp (fun _ hu => full hu) hs (hn S hs))
  have hr : 0 < (stock B).card := tables_pos _ (univ_nonempty)
  have ht : ¬ stock B ⊆ G.biUnion (alarm G g B) :=
    fun h => by have := card_le_card h; omega
  obtain ⟨f, hf, hh⟩ := not_subset.mp ht
  exact ⟨f, safe_of_clear hc hp hf hh⟩

end Erdos749.Canopy
