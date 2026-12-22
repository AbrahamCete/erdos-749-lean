import Erdos749.ShoalWindow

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

def trial (l b t : ℕ) (e : Fin 2) :=
  Splice.cut (lane l).b b t - (e.val:Word (b-(lane l).b))

def viable (l b t : ℕ) (i : Mark n) (y : ℕ) :=
  ∃ e : Fin 2, trial l b t e - Splice.cut (lane l).b b y ∈ trim l b i

def shadow (A : Set ℕ) (R : Plate l) (b t : ℕ) (i : Mark n) :=
  (house A R).filter (viable l b t i)

def partners (A : Set ℕ) (R : Plate l) (b t : ℕ) (i : Mark n) :=
  (shadow A R b t i).image (lane n).front

lemma viable_step (h : Near l n) (hn : Mature n) (hv : agrees iₙ V y)
    (hu : b ≤ (lane n).b)
    (ht : Splice.cut (lane l).b b V.val = Splice.cut (lane l).b b t) :
    viable l b t iₙ y := by
  obtain ⟨e,he,hh⟩ := cut_sum (hu.trans (lane n).right) (sum_val V y) (lane l).b
  have hw := strip (hn.crossing h.1) (high_edge l) hu hv
  refine ⟨⟨e,he⟩,?_⟩
  rw [trial,← ht,← hh]
  dsimp only
  rw [add_sub_cancel_right,add_sub_cancel_right]
  exact hw

def group (R : Plate l) (b t : ℕ) (i : Mark n) :=
  univ.biUnion fun e => region (stamp R) b (trim l b i) (trial l b t e)

lemma future (h : Near l n) (hn : Mature n) : n ∈ agenda l :=
  scheduled hn h.2.le ((hn.crossing h.1).trans (lane l).right)

lemma group_size (h : Near l n) (hn : Mature n) (hb : b ∈ spots l) (hr : Licensed R L)
    (t : ℕ) (i : Mark n) :
    (group R b t i).card ≤ 8*L*copies l*2^((lane l).a+(l-b)) := by
  obtain ⟨hi,hu⟩ := mem_Icc.mp (mem_filter.mp hb).1
  let r := 4*L*copies l*2^((lane l).a+(l-b))
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _e : Fin 2, r)
  · apply sum_le_sum
    intro e _
    exact Splice.mass hi hu hr.regular hr.many (broad_in (future h hn) hb i) (trial l b t e)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by unfold r;ring)

lemma group_mem (hb : b ∈ spots l) (hy : (y:Word l) ∈ launch R jₗ)
    (hv : viable l b t iₙ y) : (jₗ,(lane l).front y) ∈ group R b t iₙ := by
  obtain ⟨e,he⟩ := hv
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨ticket hy,?_⟩⟩
  dsimp only
  rw [(lane l).mid_val (mem_Icc.mp (mem_filter.mp hb).1).2]
  exact he

def fills (n : ℕ) (i : Mark l) := panel (ribbon l i) (lane l).a (lane n).a

lemma fill_size (h : Near l n) (hl : Mature l) (i : Mark l) :
    (fills n i).card ≤ 2^((lane n).a-(lane l).a) :=
  segment hl i (low_edge _) (low_edge _) (low_mono h.2.le)

lemma fill_mem (hn : Mature n) (h : Near l n) (hy : (y:Word l) ∈ launch R jₗ) :
    Splice.cut (lane l).a (lane n).a y ∈ fills n jₗ :=
  strip le_rfl (low_edge l) (hn.crossing h.1) (middle hy)

lemma partners_single (ha : Roof K A) (hn : Mature n) (h : Near l n) (hb : b ∈ spots l) (hr : Licensed R L) (t : ℕ) (i : Mark n) :
    (partners A R b t i).card ≤ (8*L*copies l*2^((lane l).a+(l-b))) *
      (2^((lane n).a-(lane l).a)*(4*K*2^run l)) := by
  let G (q : Mark l × Word (lane l).width) :=
    ((fills n q.1) ×ˢ lifts A l).image (fill (l := l) n q.2)
  apply le_trans _ (Nat.mul_le_mul_right _ (group_size h hn hb hr t i))
  apply by_bound _ _ _ G
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hv⟩ := mem_filter.mp hy
    obtain ⟨hw,hg⟩ := house_mem hs
    obtain ⟨i,hi⟩ := store_mem.mp hw
    refine ⟨(i,_),group_mem hb hi hv,mem_image.mpr ⟨(_,y/4^l),?_,fill_eq h y⟩⟩
    exact mem_product.mpr ⟨fill_mem hn h hi,hg⟩
  intro q _
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul (fill_size h hr.ready _) (ha.size_lifts l)

end Erdos749.Shoal
