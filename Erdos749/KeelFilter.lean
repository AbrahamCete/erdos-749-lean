import Erdos749.KeelZone

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

def trial (l b t : ℕ) (e : Fin 2) :=
  Splice.cut (lane l).b b t - (e.val:Word (b-(lane l).b))

def viable (l b t : ℕ) (i : Mark n) (y : ℕ) :=
  ∃ e : Fin 2, trial l b t e - Splice.cut (lane l).b b y ∈ trim l b i

def shadow (R : Plate l) (b t : ℕ) (i : Mark n) :=
  (shell (store R)).filter (viable l b t i)

def partners (R : Plate l) (b t : ℕ) (i : Mark n) :=
  (shadow R b t i).image (lane n).front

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

lemma partners_single (hn : Mature n) (h : Near l n) (hb : b ∈ spots l) (hr : Licensed R L) (t : ℕ) (i : Mark n) :
    (partners R b t i).card ≤ (8*L*copies l*2^((lane l).a+(l-b))) *
      (2^((lane n).a-(lane l).a)*17) := by
  let G (q : Mark l × Word (lane l).width) :=
    ((fills n q.1) ×ˢ range 17).image (fill (l := l) n q.2)
  apply le_trans _ (Nat.mul_le_mul_right _ (group_size h hn hb hr t i))
  apply by_bound _ _ _ G
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hv⟩ := mem_filter.mp hy
    obtain ⟨hg,hw⟩ := mem_shell.mp hs
    obtain ⟨i,hi⟩ := store_mem.mp hw
    refine ⟨(i,_),group_mem hb hi hv,mem_image.mpr ⟨(_,y/4^l),?_,fill_eq h y⟩⟩
    exact mem_product.mpr ⟨fill_mem hn h hi,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hg.2)⟩
  intro q _
  apply card_image_le.trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (fill_size h hr.ready _)

lemma partner_cost (hn : Mature n) (h : Near l n) (hb : Mature l → b ∈ spots l) (hr : Sealed R L) (t : ℕ) (i : Mark n) :
    (partners R b t i).card ≤ 136*L*purse n^3 * 2^((lane n).a+(l-b)) := by
  rcases hr with rfl|hr
  · simp [partners, shadow, shell]
  have hu := hr.few.trans (Nat.pow_le_pow_left (purse_mono h.2.le) 3)
  have he : (lane l).a+(l-b) + ((lane n).a-(lane l).a) =
      (lane n).a+(l-b) := by
    have hh : (lane l).a ≤ (lane n).a := low_mono h.2.le
    omega
  apply (partners_single hn h (hb hr.ready) hr t i).trans
  rw [← he,pow_add 2 ((lane l).a+(l-b)) ((lane n).a-(lane l).a)]
  calc
    _ = 136*L*copies l*(2^((lane l).a+(l-b)) * 2^((lane n).a-(lane l).a)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)

def pool (F : Fleet) (W : Zone) (t : ℕ) (i : Mark n) :=
  W.members.biUnion fun l => partners (F l) W.hi t i

lemma pool_size (hn : Mature n) (hF : earlier L F n) (hw : Good n W) (t : ℕ) (i : Mark n) :
    (pool F W t i).card ≤ 136*L*purse n^3 * 2^((lane n).width-W.save) := by
  apply (card_biUnion_le ..).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hw.prices)
  rw [mul_sum]
  exact sum_le_sum fun l hl => partner_cost hn (hw.near l hl) (hw.spots l hl)
    (hF _ (hw.near l hl).2) _ _

end Erdos749.Keel
