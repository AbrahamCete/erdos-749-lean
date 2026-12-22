import Erdos749.NarrowsLink

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ uₙ : Mark n} {jₗ vₗ : Mark l} {Y Z : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)

def narrowed (R : Plate l) (u : Mark n) (V : Word n) (w : Face n) :=
  univ.biUnion fun e : Ports => bite (stamp R) (edge n) (patch n l u) (trim l (edge n) u)
    (bot (visible n l) ((desk n).low w))
    ((look l (edge n) V).1-(e.1.val:Excess n l))
    ((look l (edge n) V).2-(e.2.val:Word (edge n-edge l)))
    (bot (l-edge n) ((desk n).high w))

lemma narrow_size (h : Near l n) (hn : Mature n) (hr : Licensed R L) (u : Mark n)
    (V : Word n) (w : Face n) : (narrowed R u V w).card ≤ 32*L := by
  apply (card_biUnion_le_card_mul _ _ (8*L) ?_).trans
  · rw [card_univ,port_card]; omega
  intro e _
  have hb := edge_mono h.2.le
  exact bite_size hb h.1 (extra_width n l)
    (hr.strong _ (pin_in hn hr.ready h hb le_rfl (high_edge n) u)
      (shapePin_size hn hr.ready h hb le_rfl (high_edge n) u)) _ _ _ _

lemma narrow_mem (h : Near l n) (hn : Mature n) (hl : Mature l)
    (hy : (y:Word l) ∈ launch R vₗ) (hx : Seen (chart n) uₙ (V-y).val) :
    (vₗ,face l y) ∈ narrowed R uₙ V (face n y) := by
  obtain ⟨e,he,hf⟩ := viable_step h hn hl hx le_rfl
  refine mem_biUnion.mpr ⟨e,mem_univ _,bite_mem.mpr ⟨ticket hl hy,?_,?_,?_,?_⟩⟩
  · dsimp only
    rw [face_low,face_low]
    exact ((h.pair hl hn).swap.along y).symm
  · dsimp only
    rw [face_low]
    exact he
  · dsimp only
    rw [face_mid h.1]
    exact hf
  dsimp only
  rw [face_end (edge_mono h.2.le) h.1,face_high,bottom h.2.le]

lemma limit_small (hf : Fixed n Y) (hh : ∀ y ∈ Y, y < K*4^n) : Y.card ≤ K := by
  rcases Y.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  exact residues Y id (x:Word n) (fun _ _ _ _ hg => hg) hh (fun y hy => hf y hy x hx)

lemma near_lifts (h : Near l n) (sl : Start l) (sn : Start n)
    (hy : ∀ y ∈ Y, y ∈ house A R) (hw : Same Y (face n)) : Limit l 4 Y := by
  intro Z hz hu
  have hf : Fixed n Z := by
    intro x hx y hy'
    exact cast_ext (edge_le n) (cast_down h.1 (hu _ hx _ hy'))
      (face_edge (hw _ (hz hx) _ (hz hy')))
  apply limit_small hf
  intro y he
  have hh := (extent (hy y (hz he))).2
  rw [pow_succ,mul_comm] at hh
  exact hh.trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (spaced sl sn h.2)))

lemma narrow_count (hn : Mature n) (h : Near l n) (sl : Start l) (sn : Start n)
    (hr : Licensed R L) {w : Face n} (hy : ∀ y ∈ Y, y ∈ house A R)
    (hw : ∀ y ∈ Y, face n y = w) (hv : ∀ y ∈ Y, Seen (chart n) iₙ (V-y).val) :
    Y.card ≤ 128*L*clash n l := by
  have hf : Same Y (face n) := fun _ ha _ hb => (hw _ ha).trans (hw _ hb).symm
  let G (q : Mark l × Face l) := Y.filter fun y : ℕ =>
    (y:Word l) ∈ launch R q.1 ∧ face l y = q.2
  apply le_trans (b:=(narrowed R iₙ V w).card*(clash n l*4))
  · apply by_bound Y _ _ G
    · intro y hy'
      obtain ⟨i,hi⟩ := store_mem.mp (house_mem (hy y hy')).1
      refine ⟨(i,face l y),?_,mem_filter.mpr ⟨hy',hi,rfl⟩⟩
      rw [← hw y hy']
      exact narrow_mem h hn hr.ready hi (hv y hy')
    intro q _
    have hs : G q ⊆ Y := filter_subset _ _
    apply near_compare hr.ready hn h.short (V:=V) (uₙ:=iₙ) (vₗ:=q.1)
      (σ:=chart n) (τ:=chart l) (fun _ hh => hv _ (hs hh))
      (fun _ hh => middle hr.ready (mem_filter.mp hh).2.1)
      (hf.mono hs) _ ((near_lifts h sl sn hy hf).mono hs)
    exact fun _ ha _ hb => (mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm
  exact (Nat.mul_le_mul_right _ (narrow_size h hn hr iₙ V w)).trans (by exact le_of_eq (by ring))

end Erdos749.Narrows
