import Erdos749.NarrowsOutfit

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

/-- The incomplete last slot is intentionally not tested. -/
def swath (S : Stripe n) (a b : ℕ) :=
  univ.filter fun X : Word (b-a) =>
    ∀ i ∈ sites n, a ≤ i → i+grain n i ≤ b →
      digit (i-a) (grain n i) X.val ∈ S i

lemma swath_in {S : Stripe n} {X : Word (b-a)} (hx : X ∈ swath S a b) :
    ∀ i ∈ sites n, a ≤ i → i+grain n i ≤ b →
      digit (i-a) (grain n i) X.val ∈ S i := (mem_filter.mp hx).2

lemma swath_mem {S : Stripe n} (h : ∀ i ∈ sites n, a ≤ i → i+grain n i ≤ b →
    digit i (grain n i) x ∈ S i) :
    Splice.cut a b x ∈ swath S a b := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i hi hl hu
  rw [crop_digit hl hu]
  exact h i hi hl hu

lemma swath_split (S : Stripe n) (hs : Site n a) (hh : a+grain n a ≤ b) :
    swath S a b ⊆ tensor (b-a) (S a) (swath S (a+grain n a) b) := by
  intro X hx
  have he : grain n a+(b-(a+grain n a))=b-a := by omega
  apply (tensor_mem he).mpr
  constructor
  · have hh' := swath_in hx _ (mem_sites.mpr hs) le_rfl hh
    rw [Nat.sub_self,digit,pow_zero,Nat.div_one] at hh'
    exact hh'
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i hi hl hu
  have hg := swath_in hx i hi (by omega) hu
  have hX : Splice.join (b-a) (bot (grain n a) X) (top (grain n a) (b-(a+grain n a)) X) = X :=
    join_split he X
  have hY := high_digit (X:=bot (grain n a) X) (Y:=top (grain n a) (b-(a+grain n a)) X)
    he (by omega : grain n a ≤ i-a) (by omega : i-a+grain n i ≤ b-a)
  rw [hX,show i-a-grain n a=i-(a+grain n a) by omega] at hY
  rwa [← hY]

lemma swath_bound {a : ℕ} (hn : Mature n) (S : Stripe n) (h : Aligned n a)
    (hu : a ≤ b) (hb : ∀ i, a ≤ i → i < b → Body n i)
    (hr : ∀ i, a ≤ i → i < b → i+grain n i > b → Aligned n i → b-i ≤ r)
    (hm : ∀ i, (S i).card ≤ 2^(grain n i + grain n i / p)) :
    (swath S a b).card ≤ 2^(b-a+(b-a)/p+r) := by
  by_cases hh : a+grain n a ≤ b
  · have hpos := grain_pos n a
    have hc := (card_le_card (swath_split S ⟨hb a le_rfl (by omega),h⟩ hh))
    rw [tensor_size (by omega)] at hc
    have ht := swath_bound hn S (grid_next hn h) hh
      (fun i hl => hb i (by omega)) (fun i hl => hr i (by omega)) hm
    apply (hc.trans (Nat.mul_le_mul (hm _) ht)).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hv := @Nat.div_add_div_le_add_div (grain n a) (b-(a+grain n a)) p
    rw [show grain n a+(b-(a+grain n a))=b-a by omega] at hv
    omega
  have ht : b-a ≤ r := by
    rcases hu.eq_or_lt with he|he
    · omega
    exact hr _ le_rfl he (by omega) h
  apply (card_le_univ _).trans
  rw [word_card,show 4=2^2 by rfl,← pow_mul]
  have := Nat.zero_le ((b-a)/p)
  exact Nat.pow_le_pow_right (by decide) (by omega)
termination_by b-a
decreasing_by omega

lemma strip_card (h : Mature n) (s : Segment n a b) (u : Mark n) :
    (swath (ribbon n u) a b).card ≤ 2^(b-a) := by
  have hh : ∀ i, (ribbon n u i).card ≤ 2^(grain n i+grain n i/0) :=
    fun i => by simpa using ribbon_size h u i
  have hc := swath_bound (r:=0) h _ s.first s.le s.body (fun i _ hi ht ha =>
    False.elim (ht.not_ge (grid_stop h ha s.last hi))) hh
  simpa using hc

lemma strip_mem (hs : Seen (chart n) uₙ x)
    (hg : ∀ i, a ≤ i → i < b → ¬Guard n i) :
    Splice.cut a b x ∈ swath (ribbon n uₙ) a b :=
  swath_mem fun i hi hl hu => hs.crop hi (hg _ hl (by have := grain_pos n i;omega))

end Erdos749.Narrows
