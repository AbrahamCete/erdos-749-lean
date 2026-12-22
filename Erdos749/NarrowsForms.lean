import Erdos749.NarrowsMass

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ uₙ : Mark n} {jₗ vₗ : Mark l} {Y Z : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)

def trim (l b : ℕ) (u : Mark n) := swath (ribbon n u) (edge l) b

lemma trim_segment (hn : Mature n) (hl : Mature l) (h : Near l n)
    (hb : edge l ≤ b) (hu : b ≤ edge n) (he : Edge b) :
    Segment n (edge l) b := by
  have hh := h.crossing hn hl
  exact (Segment.upper hn).sub hh hu (.upper hn hh (high_edge _))
    (.upper hn (hh.trans hb) he) hb

lemma trim_card (hn : Mature n) (hl : Mature l) (h : Near l n)
    (hb : edge l ≤ b) (hu : b ≤ edge n) (he : Edge b) (u : Mark n) :
    (trim l b u).card ≤ 2^(b-edge l) :=
  strip_card hn (trim_segment hn hl h hb hu he) u

lemma trim_mem (h : Near l n) (hx : Seen (chart n) uₙ x) (b : ℕ) :
    Splice.cut (edge l) b x ∈ trim l b uₙ :=
  strip_mem hx fun _ hl _ => near_unguarded h hl

def clouds (n : ℕ) (u : Mark n) : Stripe n :=
  fun i => univ.biUnion (shift (ribbon n u i))

lemma clouds_card (h : Mature n) (u : Mark n) (i : ℕ) :
    (clouds n u i).card ≤ 2^(grain n i + grain n i / 2^32) := by
  refine (card_biUnion_le_card_mul _ _ (2^grain n i)
    (fun a _ => (shift_small _ a).trans (ribbon_size h u i))).trans ?_
  rw [card_univ,Fintype.card_fin,mul_comm,pow_add]

def trail (l b : ℕ) (u : Mark n) := swath (clouds n u) b l

lemma trail_mem (hx : Seen (chart n) uₙ x) (l b : ℕ) :
    Splice.cut b l x ∈ trail l b uₙ :=
  swath_mem fun i hi _ _ => mem_biUnion.mpr ⟨_,mem_univ _,hx i hi⟩

lemma trail_card (hn : Mature n) (hc : cove n ≤ b) (hb : b ≤ l)
    (he : Edge b) (hu : l ≤ edge n) (hl : edge l ≤ b) (u : Mark n) :
    (trail l b u).card ≤ 2^(l-b+2*pitch l) := by
  apply (swath_bound (r:=pitch l) hn _ (.upper hn hc he) hb
    (fun _ hx hy => high_body hn (hc.trans hx) (hy.trans_le hu)) _ (clouds_card hn u)).trans
  · have hh := strip_small l
    rw [Timber.lag_eq] at hh
    apply Nat.pow_le_pow_right (by decide)
    norm_num at hh ⊢
    omega
  intro i hi hg ht _
  rw [immutable hn (hc.trans hi)] at ht
  have := pitch_mono hg.le
  omega

def shapePin (l b : ℕ) (u : Mark n) :=
  pinFour (desk l) (visible n l) b (patch n l u) (trim l b u)

def shapeMass (l b : ℕ) (u : Mark n) :=
  wideFour (desk l) (visible n l) b (patch n l u) (trim l b u)

def gapBox (l : ℕ) :=
  tensor (desk l).a ({0} : Finset (Word (lo l))) (univ : Finset (Word (tip l-place l)))

def shapeFar (l b : ℕ) (u : Mark n) :=
  (desk l).cage b (gapBox l) {0} (trail l b u)

lemma half_vis (h : Near l n) (hn : Mature n) (_hl : Mature l) :
    (desk l).a/2 ≤ visible n l := by
  have ha := hn.low_mask
  have hb := (desk_low l).trans (open_le l)
  have := pitch_mono h.2.le
  unfold lo at ha
  unfold visible
  omega

lemma shapePin_size (hn : Mature n) (hl : Mature l) (h : Near l n)
    (hb : edge l ≤ b) (hu : b ≤ edge n) (he : Edge b) (u : Mark n) :
    (shapePin l b u).card ≤ 2^((desk l).width-(desk l).a/2) := by
  exact (pinFour_card hb (hu.trans h.1) (extra_width n l) (patch_size (h.pair hl hn).swap u)
    (trim_card hn hl h hb hu he u)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_left (half_vis h hn hl) _))

lemma shapeMass_size (hn : Mature n) (hl : Mature l) (h : Near l n)
    (hb : edge l ≤ b) (hu : b ≤ edge n) (he : Edge b) (u : Mark n) :
    (shapeMass l b u).card ≤ 2^((desk l).width+(desk l).bump) := by
  exact wideFour_card hb (hu.trans h.1) (extra_width n l)
    (by rw [vis_comm];exact (h.pair hl hn).broad)
    (patch_size (h.pair hl hn).swap u) (trim_card hn hl h hb hu he u)

lemma shapeFar_size (hn : Mature n) (hl : Mature l)
    (hc : cove n ≤ b) (hb : b ≤ l) (he : Edge b) (hu : l ≤ edge n) (ha : edge l ≤ b)
    (u : Mark n) : (shapeFar l b u).card ≤ 2^((desk l).width-(desk l).a/2) := by
  rw [shapeFar,Lane.cage_size (D:=desk l) ha hb,gapBox,tensor_size hl.wing,
    card_singleton,card_singleton,one_mul,one_mul,card_univ,word_card]
  apply (Nat.mul_le_mul_left _ (trail_card hn hc hb he hu ha u)).trans
  rw [show 4=2^2 by rfl,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Lane.width,hl.mask,desk_high,tip,Nat.add_sub_cancel_left,opening,lo]
  have := span_le l
  omega

end Erdos749.Narrows
