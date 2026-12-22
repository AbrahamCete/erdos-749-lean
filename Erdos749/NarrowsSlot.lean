import Erdos749.NarrowsPass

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

/-- Only low physical body positions address the phase table. In particular
the key does not depend on the as yet unchosen front ticket. -/
abbrev Key (n : ℕ) := Word (place n-lo n) × Word (cove n-tip n)
def key (n x : ℕ) : Key n :=
  (Splice.cut (lo n) (place n) x, Splice.cut (tip n) (cove n) x)

lemma key_eq (h : Mature n) (hi : cove n ≤ i) (he : (x:Word i) = (y:Word i)) :
    key n x = key n y :=
  Prod.ext (prefix_cut ((place_tip _).trans (h.tip_end.trans hi)) he) (prefix_cut hi he)

def Guard (n i : ℕ) := n ≤ 2*i ∧ i + grain n i + 2^26*pitch n ≤ edge n

lemma Guard.high (h : Guard n i) (hn : Mature n) : cove n ≤ i := by
  have hh := hn.cove_bound
  obtain ⟨hl,_⟩ := h
  norm_num at hh
  omega

lemma no_guard (h : Mature n) (hi : i < cove n) : ¬Guard n i :=
  fun hg => hi.not_ge (hg.high h)

lemma low_unguarded (hn : Mature n) (hi : i < cove n) (ht : n ≤ 2*l) : ¬Guard l i := by
  have hh := hn.cove_bound
  norm_num at hh
  intro hg
  have := hg.1
  omega

lemma near_unguarded (h : Near l n) (hi : edge l ≤ i) : ¬ Guard n i := by
  intro hg
  have hh := hg.2
  have hh' := strip_small l
  have := pitch_pos n
  have := pitch_mono h.2.le
  have := h.1
  rw [Timber.lag_eq] at hh'
  norm_num at hh hh'
  omega

abbrev Phase (n : ℕ) := (i : ↥(sites n)) → Turn (grain n i.val)
abbrev Table (n : ℕ) := Key n → Phase n

def adjust (σ : Table n) (i : ℕ) (hi : i ∈ sites n) (x : ℕ) : Turn (grain n i) :=
  if Guard n i then σ (key n x) ⟨i,hi⟩ else 0

lemma high_body (h : Mature n) (ha : cove n ≤ i) (hb : i < edge n) : Body n i :=
  ⟨(lo_place n).trans ((place_tip n).trans (h.tip_end.trans ha)),hb,
    Or.inr (h.tip_end.trans ha)⟩

structure Segment (n a b : ℕ) : Prop where
  le : a ≤ b
  first : Aligned n a
  last : Aligned n b
  body : ∀ i, a ≤ i → i < b → Body n i

namespace Segment

lemma initial (h : Mature n) : Segment n (lo n) (place n) :=
  ⟨lo_place _,h.align_lo,h.align_place,fun _ hl hu =>
    ⟨hl,hu.trans_le ((place_tip _).trans (h.tip_end.trans h.cove_edge)),Or.inl hu⟩⟩

lemma lower (h : Mature n) : Segment n (tip n) (cove n) :=
  ⟨h.tip_end,h.align_tip,h.align_cove,fun _ hl hu =>
    ⟨(lo_place _).trans ((place_tip _).trans hl),hu.trans_le h.cove_edge,Or.inr hl⟩⟩

lemma upper (h : Mature n) : Segment n (cove n) (edge n) :=
  ⟨h.cove_edge,h.align_cove,h.align_edge,fun _ => high_body h⟩

lemma after (h : Mature n) : Segment n (tip n) (edge n) :=
  ⟨h.tip_end.trans h.cove_edge,h.align_tip,h.align_edge,fun _ hl hu =>
    ⟨(lo_place _).trans ((place_tip _).trans hl),hu,Or.inr hl⟩⟩

lemma sub (h : Segment n a b) (hl : a ≤ c) (hu : d ≤ b)
    (ha : Aligned n c) (hb : Aligned n d) (he : c ≤ d) : Segment n c d :=
  ⟨he,ha,hb,fun _ hx hy => h.body _ (hl.trans hx) (hy.trans_le hu)⟩

lemma site (h : Segment n a b) (ht : a < b) : Site n a :=
  ⟨h.body _ le_rfl ht,h.first⟩

lemma right (h : Segment n a b) (hn : Mature n) (ht : a < b) : a+grain n a ≤ b :=
  grid_stop hn h.first h.last ht

lemma tail (h : Segment n a b) (hn : Mature n) (ht : a < b) : Segment n (a+grain n a) b :=
  h.sub (Nat.le_add_right ..) le_rfl (grid_next hn h.first) h.last (h.right hn ht)

end Segment

lemma crop_digit (ha : a ≤ i) (hb : i+w ≤ b) (x : ℕ) :
    digit (i-a) w (Splice.cut a b x).val = digit i w x := by
  rw [digit_top,Splice.cut,top_cast (by omega),Nat.div_div_eq_div_mul,← pow_add,
    Nat.add_sub_of_le ha]
  rfl

lemma low_digit {X : Word u} {Y : Word v} (h : u+v=m) (hi : i+w ≤ u) :
    digit i w (Splice.join m X Y).val = digit i w X.val := by
  have hh : ((Splice.join m X Y).val:Word u) = (X.val:Word u) :=
    (bot_join h X Y).trans (ZMod.natCast_zmod_val _).symm
  exact cast_top hi hh

lemma high_digit {X : Word u} {Y : Word v} (h : u+v=m) (ha : u ≤ i) (hi : i+w ≤ m) :
    digit i w (Splice.join m X Y).val = digit (i-u) w Y.val := by
  let Z := Splice.join m X Y
  have hh : (↑(Z.val/4^u):Word v) = (Y.val:Word v) :=
    (top_join h X Y).trans (ZMod.natCast_zmod_val _).symm
  have hu := cast_top (by omega : i-u+w ≤ v) hh
  rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le ha] at hu
  exact hu

lemma at_origin {X : Word w} : digit 0 w X.val = X := by simp [digit]

abbrev First (n : ℕ) := Word (place n-lo n)
abbrev Second (n : ℕ) := Word (edge n-tip n)

def address (n : ℕ) (X : First n) (Y : Second n) : Key n :=
  (X,bot (cove n-tip n) Y)

lemma address_eq (h : Mature n) {X : First n} {Y : Second n}
    (hx : Splice.cut (lo n) (place n) z = X)
    (hy : Splice.cut (tip n) (edge n) z = Y) : key n z = address n X Y := by
  rw [address,← hx,← hy,bottom h.cove_edge]
  rfl

def localWord (n : ℕ) (X : First n) (Y : Second n) (i : ℕ) :=
  if i < place n then digit (i-lo n) (grain n i) X.val else digit (i-tip n) (grain n i) Y.val

lemma local_eq (h : Mature n) (hi : Site n i)
    {X : First n} {Y : Second n} (hx : Splice.cut (lo n) (place n) z = X)
    (hy : Splice.cut (tip n) (edge n) z = Y) :
    localWord n X Y i = digit i (grain n i) z := by
  rw [localWord,← hx,← hy]
  split
  · rename_i ht
    exact crop_digit hi.1.1 (grid_stop h hi.2 h.align_place ht) _
  rename_i ht
  exact crop_digit (hi.1.2.2.resolve_left ht) (hi.end_le h) _

lemma twice_run (hn : Mature n) (i : ℕ) : 2*run n ∣ grain n i := by
  apply dvd_trans _ (grain_base n i)
  have hh := hn.big_pitch
  rw [purse,← pow_mul,basePitch,pitch] at hh
  rw [run,mul_comm,← pow_succ,basePitch,pitch]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  exact pow_dvd_pow _ (by have := hn.late;omega)

lemma half_eq (hn : Mature n) (i : ℕ) : grain n i/2 + grain n i/2 = grain n i := by
  have hh : 2 ∣ grain n i := dvd_trans (dvd_mul_right ..) (twice_run hn i)
  rw [← Nat.two_mul,Nat.mul_div_cancel' hh]

set_option exponentiation.threshold 2048 in
lemma thick (hn : Mature n) (i : ℕ) : 2^128 ≤ grain n i := by
  apply le_trans _ (hn.big_pitch.trans (grain_lb n i))
  exact ((by decide : 2^128 ≤ 2^240).trans hn.purse_big).trans
    ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (purse_pos n) (by decide)))

end Erdos749.Narrows
