import Erdos749.TrellisRows

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open Submodule Module Function
variable {K V W : Type} [AddCommGroup W] {s : Finset V} {F : V → W} {p d : ℕ}

def back (F : V → W) (t : W) (x : V) := t - F x

lemma back_cell (s : Finset V) (F : V → W) (t z : W) :
    cell s (back F t) z = cell s F (t-z) := by
  ext x
  simp only [mem_cell, back]
  exact and_congr_right fun _ => ⟨fun h => by rw [← h, sub_sub_cancel],
    fun h => by rw [h, sub_sub_cancel]⟩

lemma back_hits (s : Finset V) (F : V → W) (D : Finset W) (t : W) :
    hits s (back F t) D = hits s F (D.map (Equiv.subLeft t).toEmbedding) := by
  apply sum_congr rfl
  intro x _
  have hx : F x ∈ D.map (Equiv.subLeft t).toEmbedding ↔ t - F x ∈ D := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,he⟩
      change t - y = F x at he
      rw [← he, sub_sub_cancel]
      exact hy
    · exact fun h => ⟨_, h, sub_sub_cancel _ _⟩
  simp only [hx, back]

lemma Prefix.back_bound [Fintype W] (h : Prefix p s F) (D : Finset W) (t : W)
    (hD : D.card ≤ p^750) :
    hits s (back F t) D ≤ 2 * quota p s / (p : ℝ)^750 := by
  rw [back_hits, hits_fibres]
  exact h _ (by rwa [card_map])

variable [Field K] [Fintype K] [AddCommGroup V] [Module K V]

lemma row_flat (H : V →ₗ[K] Plane K d) (hi : Injective fun x => (F x, H x))
    (hf : ∀ a, finrank K (span K (cell s F a : Set V)) ≤ d)
    (t a : W) (u b : Plane K d) :
    (passing s (back F t) (back H u) (graph K d) a b).card ≤ limit d := by
  let S := span K (cell s F (t-a) : Set V)
  let L : S →ₗ[K] Plane K d := (-H).comp S.subtype
  let g x := (u - H x) - b
  apply le_trans _ (graph_flat (hf (t-a)) (u-b) L)
  apply card_le_card_of_injOn g
  · intro x hx
    obtain ⟨⟨hs,hF⟩,hg⟩ := mem_passing.mp hx
    have hh : x ∈ S := subset_span (mem_cell.mpr ⟨hs, by
      change t-F x = a at hF
      rw [← hF, sub_sub_cancel]⟩)
    simp only [Finset.mem_coe, mem_filter]
    refine ⟨hg, ⟨x,hh⟩, ?_⟩
    change u - H x - b = -H x + (u-b)
    abel
  · intro x hx y hy he
    have hh : t-F x = t-F y :=
      (mem_passing.mp hx).1.2.trans (mem_passing.mp hy).1.2.symm
    exact hi (Prod.ext (sub_right_inj.mp hh) (sub_right_inj.mp (sub_left_inj.mp he)))

end Erdos749.Trellis
