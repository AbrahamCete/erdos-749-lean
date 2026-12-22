import Erdos749.NarrowsWindow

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

abbrev Probe (n l b : ℕ) := Excess n l × Word (b-edge l)

def look (l b : ℕ) (V : Word n) : Probe n l b :=
  (addon n l (hand l V.val),Splice.cut (edge l) b V.val)

def viable (l b : ℕ) (t : Probe n l b) (i : Mark n) (y : ℕ) :=
  ∃ e : Ports,
    t.1 - (e.1.val:Excess n l) - addon n l (hand l y) ∈ patch n l i ∧
    t.2 - (e.2.val:Word (b-edge l)) - Splice.cut (edge l) b y ∈ trim l b i

lemma viable_step (h : Near l n) (hn : Mature n) (hl : Mature l)
    (hx : Seen (chart n) iₙ (V-y).val) (hu : b ≤ edge n) :
    viable l b (look l b V) iₙ y := by
  obtain ⟨e,he⟩ := addon_sum (h.pair hl hn).swap (V:=V) y
  obtain ⟨f,hf,hg⟩ := cut_sum (hu.trans (edge_le n)) (sum_val V y) (edge l)
  refine ⟨(e,⟨f,hf⟩),?_,?_⟩
  · dsimp only [look]
    rw [← he,add_sub_cancel_right,add_sub_cancel_right]
    exact patch_mem (h.pair hl hn).swap hx
  dsimp only [look]
  rw [← hg,add_sub_cancel_right,add_sub_cancel_right]
  exact trim_mem h hx b

def group (R : Plate l) (b : ℕ) (t : Probe n l b) (i : Mark n) :=
  univ.biUnion fun e : Ports => beach (stamp R) (visible n l) b (patch n l i) (trim l b i)
    (t.1-(e.1.val:Excess n l)) (t.2-(e.2.val:Word (b-edge l)))

lemma group_size (h : Near l n) (hn : Mature n) (hb : edge l ≤ b) (hu : b ≤ edge n)
    (he : Edge b) (hr : Licensed R L) (t : Probe n l b) (i : Mark n) :
    (group R b t i).card ≤ 32*L*copies l*2^(visible n l+(l-b)) := by
  let r := 8*L*copies l*2^(visible n l+(l-b))
  apply (card_biUnion_le_card_mul _ _ r ?_).trans
  · rw [card_univ,port_card]; exact le_of_eq (by unfold r;ring)
  intro e _
  exact beach_size hb (hu.trans h.1) (extra_width n l)
    (by rw [vis_comm];exact (h.pair hr.ready hn).broad) hr.regular hr.many
    (mass_in hn hr.ready h hb hu he i) _ _

lemma group_mem (hl : Mature l) (hb : b ≤ l) {t : Probe n l b}
    (hy : (y:Word l) ∈ launch R jₗ) (hv : viable l b t iₙ y) :
    (jₗ,face l y) ∈ group R b t iₙ := by
  obtain ⟨e,he,hf⟩ := hv
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨ticket hl hy,?_,?_⟩⟩
  · dsimp only
    rw [face_low]
    exact he
  dsimp only
  rw [face_mid hb]
  exact hf

def partners (A : Set ℕ) (R : Plate l) (b : ℕ) (t : Probe n l b) (i : Mark n) :=
  ((house A R).filter (viable l b t i)).image (face n)

lemma partners_single (ha : Roof K A) (hn : Mature n) (h : Near l n)
    (hb : edge l ≤ b) (hu : b ≤ edge n) (he : Edge b) (hr : Licensed R L)
    (t : Probe n l b) (i : Mark n) :
    (partners A R b t i).card ≤ (32*L*copies l*2^(visible n l+(l-b))) *
      (2^extra l n*(4*K*2^run l)) := by
  let G (q : Mark l × Face l) :=
    ((patch l n q.1) ×ˢ lifts A l).image (fill (l := l) n q.2)
  apply le_trans _ (Nat.mul_le_mul_right _ (group_size h hn hb hu he hr t i))
  apply by_bound _ _ _ G
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hv⟩ := mem_filter.mp hy
    obtain ⟨hw,hg⟩ := house_mem hs
    obtain ⟨i,hi⟩ := store_mem.mp hw
    refine ⟨(i,_),group_mem hr.ready (hu.trans h.1) hi hv,
      mem_image.mpr ⟨(_,y/4^l),?_,fill_eq h hr.ready hn y⟩⟩
    exact mem_product.mpr ⟨patch_mem (h.pair hr.ready hn) (middle hr.ready hi),hg⟩
  intro q _
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul (patch_size (h.pair hr.ready hn) _) (ha.size_lifts l)

end Erdos749.Narrows
