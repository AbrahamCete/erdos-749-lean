import Erdos749.ShoalFlank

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

lemma along (hl : Mature l) (sl : Start l) :
    ∃ d, wall (slot l) + d + d = wall (slot l + 1) ∧
      l + run l ≤ wall (slot l + 1) ∧
      (l + run l ≤ wall (slot l) + d ∨ wall (slot l) + d ≤ l) := by
  obtain ⟨k,hk⟩ := run_half hl
  have he : run l ∣ wall (slot l) :=
    ((dvd_mul_left _ 2).trans (run_half hl)).trans
      (by rw [← pitch_slot l]; exact align _)
  have hh : run l ∣ wall (slot l+1) := by
    rw [wall_succ,pitch_slot]
    exact dvd_add he ((dvd_mul_left _ 2).trans (run_half hl))
  refine ⟨run l*k,?_,step sl hh (wall_gt l),?_⟩
  · rw [wall_succ,pitch_slot,hk];ring
  rcases le_or_gt (wall (slot l)+run l*k) l with h|h
  · exact Or.inr h
  exact Or.inl (step sl (dvd_add he (dvd_mul_right ..)) h)

lemma far_lifts (hn : Mature n) (hl : Mature l) (sl : Start l)
    (ha : (lane n).a ≤ l) (hu : l < (lane n).b)
    (hy : ∀ y ∈ Y, y ∈ house A R) (hv : ∀ y ∈ Y, agrees iₙ V y) :
    LiftLimit l Y := by
  have hw : slot l ∈ inside n := mem_inside.mpr
    ⟨(show (lane n).a ≤ wall (slot (lane n).a) from (low_edge _).ge).trans
      (wall_mono.monotone (slot_mono ha)),
      (wall_mono.monotone (show slot l+1 ≤ slot (lane n).b from
        by
          apply Nat.lt_of_not_ge
          intro h
          have hh := wall_mono.monotone h
          rw [show wall (slot (lane n).b)=(lane n).b from high_edge _] at hh
          exact (hu.not_ge (hh.trans (wall_le _))))).trans (wall_le _)⟩
  have hd := (mem_inside.mp hw).2.trans (lane n).right
  obtain ⟨d,hd',hb,hz⟩ := along hl sl
  intro Z hZ u hlo
  let G (p : ℕ × ℕ) := Z.filter fun y => y/4^(l+run l)=p.1 ∧
    Splice.cut (wall (slot l)+d) (wall (slot l+1)) (difference V y) +
    Splice.cut (wall (slot l)+d) (wall (slot l+1)) y + p.2 =
    Splice.cut (wall (slot l)+d) (wall (slot l+1)) V.val
  apply le_trans _ (show (range 4 ×ˢ range 2).card * 4 ≤ 64 by simp)
  apply by_bound _ _ _ G
  · intro y h
    obtain ⟨e,he,hc⟩ := cut_sum hd (difference_sum V y) (wall (slot l)+d)
    have hh := (extent (hy y (hZ h))).2
    rw [pow_succ,mul_comm] at hh
    exact ⟨(_,e),mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul
      (by positivity)).mpr hh),mem_range.mpr he⟩,mem_filter.mpr ⟨h,rfl,hc⟩⟩
  intro p _
  apply slice_cost (k:=l+run l) (x:=u.val) (q:=p.1) (e:=p.2) (V:=V)
    (wall_le l) (Nat.le_add_right ..) hb hd hd' hz (ribbon_open hn iₙ hw)
  · intro y h
    rw [hlo y (mem_filter.mp h).1,ZMod.natCast_zmod_val]
  · exact fun _ h => (mem_filter.mp h).2.1
  · intro y h
    exact (cut_panel (low_edge n)).mp (hv y (hZ (mem_filter.mp h).1)) _ hw
  exact fun _ h => (mem_filter.mp h).2.2

end Erdos749.Shoal
