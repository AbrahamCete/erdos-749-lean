import Erdos749.NarrowsPin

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

abbrev Slice (n l : ℕ) := Probe n l (rim n l)
abbrev Focus (n l : ℕ) := Face n × Slice n l

def zoom (l : ℕ) (V : Word n) : Focus n l :=
  (face n V.val,look l (rim n l) V)

def distinct (A : Set ℕ) (R : Plate l) (i : Mark n) (p : Slice n l) :=
  partners A R (rim n l) p i

lemma distinct_mem (hn : Mature n) (hl : Mature l) (h : Near l n)
    (hy : y ∈ house A R) (hv : Seen (chart n) iₙ (V-y).val) :
    face n y ∈ distinct A R iₙ (zoom l V).2 :=
  mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,viable_step h hn hl hv (rim_le n l)⟩,rfl⟩

def price (K L n : ℕ) := 2^18*K*L*purse n

lemma size_distinct (ha : Roof K A) (hn : Mature n) (sn : Start n) (sl : Start l)
    (h : Near l n) (hr : Licensed R L) (i : Mark n) (p : Slice n l) :
    (distinct A R i p).card ≤ price K L n * 2^((desk n).width-saving n l) := by
  apply (partners_single ha hn h (rim_lower h) (rim_le n l) (mem_filter.mp (rim_in h)).2 hr p i).trans
  have he := budget hn hr.ready sn sl h
  have hv := extra_width l n
  rw [vis_comm] at hv
  have hu : visible n l+(l-rim n l)+extra l n+run l ≤ (desk n).width-saving n l := by omega
  calc
    _ = 128*K*L*copies l*
          2^(visible n l+(l-rim n l)+extra l n+run l) := by
      rw [pow_add _ _ (run l),pow_add _ _ (extra l n)]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 128 ≤ 2^18)))
      ((copies_le hr.ready).trans (purse_mono h.2.le))) (Nat.pow_le_pow_right (by decide) hu)

lemma slice_small (h : Near l n) :
    extra n l + (rim n l-edge l) ≤ 25*pitch n := by
  have := Paired.extra_bound (s:=n) (t:=l)
  have := pitch_mono h.2.le
  have := rim_size h
  omega

def options (A : Set ℕ) (R : Plate l) (n : ℕ) :=
  univ.image fun p : Mark n × Slice n l => distinct A R p.1 p.2

lemma offered (A : Set ℕ) (R : Plate l) (i : Mark n) (p : Slice n l) :
    distinct A R i p ∈ options A R n := mem_image.mpr ⟨(i,p),mem_univ _,rfl⟩

lemma options_size (A : Set ℕ) (R : Plate l) (n : ℕ) :
    (options A R n).card ≤ 2*copies n * 4^(extra n l+(rim n l-edge l)) := by
  unfold options
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,marks,Fintype.card_prod (α:=Excess n l),word_card,word_card,pow_add]

lemma options_price (ha : Roof K A) (hn : Mature n) (sn : Start n) (sl : Start l)
    (h : Near l n) (hr : Licensed R L) {W : Finset (Word (desk n).width)}
    (hw : W ∈ options A R n) :
    W.card ≤ price K L n * 2^((desk n).width-saving n l) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hw
  exact size_distinct ha hn sn sl h hr _ _

end Erdos749.Narrows
