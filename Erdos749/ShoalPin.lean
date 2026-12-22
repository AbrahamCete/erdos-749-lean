import Erdos749.ShoalFocus

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)

def narrowed (R : Plate l) (u : Mark n) (t : ℕ) (w : Word (lane n).width) :=
  univ.biUnion fun e => fixAt (stamp R) (lane n).b (trim l (lane n).b u)
    (bot (lane l).a ((lane n).low w)) (trial l (lane n).b t e)
    (bot (l-(lane n).b) ((lane n).high w))

lemma narrow_size (h : Near l n) (hn : Mature n) (hr : Licensed R L) (u : Mark n) (t : ℕ)
    (w : Word (lane n).width) : (narrowed R u t w).card ≤ 8*L := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _e : Fin 2, 4*L)
  · apply sum_le_sum
    intro e _
    exact pin_bound (high_mono h.2.le) h.1 hr.regular (pin_in (future h hn) h.spot u)
      (trim_size hn (high_mono h.2.le) (high_edge n) u) _ _ _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

lemma narrow_mem (h : Near l n) {i : Mark l} (hy : (y:Word l) ∈ launch R i)
    {u : Mark n} (hv : viable l (lane n).b t u y) :
    (i,(lane l).front y) ∈ narrowed R u t ((lane n).front y) := by
  obtain ⟨e,he⟩ := hv
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_fixAt.mpr ⟨ticket hy,?_,?_,?_⟩⟩
  · dsimp only
    rw [Lane.low_val,Lane.low_val,bot_cast (low_mono h.2.le)]
  · dsimp only
    rw [(lane l).mid_val h.1]
    exact he
  · dsimp only
    rw [(lane l).end_val (high_mono h.2.le) h.1,Lane.high_val, bottom h.2.le]


lemma near_lifts (h : Near l n) (sl : Start l) (sn : Start n)
    (hy : ∀ y ∈ Y, y ∈ house A R) {w : Word (lane n).width}
    (hw : ∀ y ∈ Y, (lane n).front y = w) : LiftLimit l Y := by
  intro Z hz u hu
  rcases Z.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  refine residues Z id (x:Word n) (fun _ _ _ _ he => he)
    (fun y he => (extent (hy y (hz he))).2.trans_le ?_) ?_
  · rw [pow_succ]
    have := Nat.pow_le_pow_right (by decide : 0 < 4) (spaced sl sn h.2)
    omega
  intro y he
  apply cast_ext (lane n).right
  · exact cast_down h.1 ((hu _ he).trans (hu _ hx).symm)
  dsimp only [id]
  rw [← Lane.high_val,← Lane.high_val,hw _ (hz he),hw _ (hz hx)]

lemma narrow_count (hn : Mature n) (h : Near l n) (sl : Start l) (sn : Start n)
    (hr : Licensed R L) {w : Word (lane n).width}
    (hy : ∀ y ∈ Y, y ∈ house A R)
    (hw : ∀ y ∈ Y, (lane n).front y = w) (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ 2048*L*clash n l := by
  have hh : Y.card ≤ (narrowed R iₙ V.val w).card*(256*clash n l) := by
    apply ticket_bound (R := R) (U:=((lane n).low w).val) hn hr.ready h.2.le _
      (near_lifts h sl sn hy hw) _ _ hv
    · intro x hx
      obtain ⟨i,hi⟩ := store_mem.mp (house_mem (hy x hx)).1
      rw [← hw x hx]
      exact ⟨i, hi, narrow_mem h hi (viable_step h hn (hv x hx) le_rfl rfl)⟩
    intro x hx
    rw [← hw x hx, Lane.low_val]
    symm
    exact (cast_down ((lane n).left.trans (lane n).right)
      (ZMod.natCast_zmod_val ((x:Word (lane n).a).val:Word n))).trans (ZMod.natCast_zmod_val _)
  apply hh.trans
  apply (Nat.mul_le_mul_right _ (narrow_size h hn hr iₙ V.val w)).trans
  exact le_of_eq (by ring)

end Erdos749.Shoal
