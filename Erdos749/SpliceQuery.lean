import Erdos749.SpliceLayer

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n} {P : Packet D k} {S : Bands D} {α : Tags k}
variable {Ω Γ I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}

namespace Packet

lemma query_size (P : Packet D k) (W : Finset (Word D.width)) (t : Word D.width) :
    (P.query W t).card ≤ ∑ i, ∑ e, mixed W (P.core i) (t-P.slip i e) := by
  apply by_parts _ Prod.fst univ (fun _ _ => mem_univ _)
  intro i _
  refine le_trans ?_ (bank_size (s := W) (t := P.core i) (fun e => t-P.slip i e))
  apply card_le_card_of_injOn (fun z => t-z.2)
  · intro z hz
    obtain ⟨hy,hi⟩ := mem_cell.mp hz
    obtain ⟨ht,hw⟩ := mem_filter.mp hy
    obtain ⟨e,he⟩ := (mem_filter.mp ht).2
    rw [hi] at he
    exact bank_plus hw he ⟨e,sub_add_sub_cancel ..⟩
  · intro z hz y hy he
    exact Prod.ext ((mem_cell.mp hz).2.trans (mem_cell.mp hy).2.symm)
      (sub_right_injective he)

def batch [Fintype I] (P : Packet D k) (W : Finset (Word D.width))
    (t : I → Word D.width) := univ.biUnion fun i => P.query W (t i)

lemma batch_mem [Fintype I] {W : Finset (Word D.width)} {t : I → Word D.width}
    {x : Tags k × Word D.width} (hx : x ∈ P.tickets) (h : ∃ i, t i - x.2 ∈ W) :
    x ∈ P.batch W t := by
  obtain ⟨i,hi⟩ := h
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩

end Packet

lemma query_light (hb : 0 < b₀) {W : Finset (Word D.width)}
    (h : ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ u₀)
    (t : Word D.width) :
    Light (fun w : Dice Ω n k => ((print D f w).query W t).card)
      (4*b₀) (2*k*(4*u₀)) := by
  let Y (u : Phase (Word n) k) (i : Tags k) (e : Ports) (w : Ω) : ℝ :=
    mixed W (f w) (t - (D.front (u i).val + D.offset e))
  have he : (Fintype.card Ports : ℝ) = 4 := by rw [port_card]; norm_num
  rw [← he]
  apply layer_law hb Y (fun _ _ _ => h _)
  · intro w
    refine ⟨by positivity,?_⟩
    dsimp only [Y]
    simp only [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((print D f w).query_size W t)
  intro u i j x
  exact Nat.cast_nonneg _

lemma batch_light [Fintype I] [Nonempty I] (hb : 0 < b₀) {W : Finset (Word D.width)}
    (h : ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ u₀)
    (t : I → Word D.width) :
    Light (fun w : Dice Ω n k => ((print D f w).batch W t).card)
      (Fintype.card I*(4*b₀)) (Fintype.card I*(2*k*(4*u₀))) := by
  apply cover_law (by positivity)
    (fun i w => (((print D f w).query W (t i)).card:ℝ)) (fun i => query_light hb h _)
  intro w
  refine ⟨by positivity,?_⟩
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (card_biUnion_le ..)

end Erdos749.Splice
