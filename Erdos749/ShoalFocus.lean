import Erdos749.ShoalScreen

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

abbrev Slice (n l : ℕ) := Word (rim n l-(lane l).b)
abbrev Focus (n l : ℕ) := Word (lane n).width × Slice n l

def aim (l : ℕ) (V : Word n) : Focus n l :=
  ((lane n).front V.val, Splice.cut (lane l).b (rim n l) V.val)

def distinct (A : Set ℕ) (R : Plate l) (i : Mark n) (p : Slice n l) :=
  partners A R (rim n l) (4^(lane l).b*p.val) i

lemma distinct_mem (hn : Mature n) (h : Near l n) (hy : y ∈ house A R) (hv : agrees iₙ V y) :
    (lane n).front y ∈ distinct A R iₙ (aim l V).2 := by
  apply mem_image.mpr
  refine ⟨y,mem_filter.mpr ⟨hy,viable_step h hn hv (rim_le n l) ?_⟩,rfl⟩
  exact (Timber.cut_full _ _ _).symm

def price (K L n : ℕ) := 32*K*L*purse n

lemma size_distinct (ha : Roof K A) (hn : Mature n) (sn : Start n) (sl : Start l)
    (h : Near l n) (hr : Licensed R L) (i : Mark n) (p : Slice n l) :
    (distinct A R i p).card ≤ price K L n * 2^((lane n).width-saving n l) := by
  apply (partners_single ha hn h (rim_in h) hr _ _).trans
  have he := budget hn hr.ready sn sl h
  have hm : (lane l).a ≤ (lane n).a := low_mono h.2.le
  have hu : (lane l).a+(l-rim n l)+((lane n).a-(lane l).a)+run l ≤
      (lane n).width-saving n l := by omega
  calc
    _ = 32*K*L*copies l*
          2^((lane l).a+(l-rim n l)+((lane n).a-(lane l).a)+run l) := by
      rw [pow_add _ _ (run l),pow_add _ _ ((lane n).a-(lane l).a)]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
      ((copies_le hr.ready).trans (purse_mono h.2.le))) (Nat.pow_le_pow_right (by decide) hu)

def options (A : Set ℕ) (R : Plate l) (n : ℕ) :=
  univ.image fun p : Mark n × Slice n l => distinct A R p.1 p.2

lemma offered (A : Set ℕ) (R : Plate l) (i : Mark n) (p : Slice n l) :
    distinct A R i p ∈ options A R n := mem_image.mpr ⟨(i,p),mem_univ _,rfl⟩

lemma options_size (A : Set ℕ) (R : Plate l) (n : ℕ) :
    (options A R n).card ≤ 2*copies n * 4^(rim n l-(lane l).b) := by
  unfold options
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,marks,word_card]

lemma options_price (ha : Roof K A) (hn : Mature n) (sn : Start n) (sl : Start l)
    (h : Near l n) (hr : Licensed R L) {W : Finset (Word (lane n).width)}
    (hw : W ∈ options A R n) :
    W.card ≤ price K L n * 2^((lane n).width-saving n l) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hw
  exact size_distinct ha hn sn sl h hr _ _

end Erdos749.Shoal
