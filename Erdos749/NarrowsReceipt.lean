import Erdos749.NarrowsReserve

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

variable {E Y Z : Finset ℕ} {uₙ : Mark n} {vₗ : Mark l} {V : Word n}
variable {σ : Table n} {τ : Table l}

abbrev Receipt := Ports × Ports
abbrev Face (n : ℕ) := Word (desk n).width
abbrev Hand (n : ℕ) := Word (desk n).a

lemma receipts : (univ : Finset Receipt).card = 16 := by simp [Receipt,Ports]

def balance (n : ℕ) (X : Hand n) (p : Ports) :=
  Splice.join (desk n).a (bot (lo n) X)
    (top (lo n) (tip n-place n) X - (p.1.val:Word (tip n-place n)) + (p.2.val:Word _))

/-- The arithmetic defect of both cuts takes sixteen values. -/
def settle (n : ℕ) (X : Face n) (p : Receipt) :=
  Splice.join (desk n).width (balance n ((desk n).low X) p.1)
    ((desk n).high X - (p.2.1.val:Word (n-edge n)) + (p.2.2.val:Word _))

lemma hand_sum (hn : Mature n) (he : (x:Word n)+y=z) :
    ∃ p : Ports, hand n x + hand n y = balance n (hand n z) p := by
  obtain ⟨e,he',hh⟩ := cut_sum (hn.tip_end.trans hn.cove_le) he (place n)
  have hl : (x:Word (lo n))+y=z := by
    rw [← Nat.cast_add]
    exact cast_down (hn.low_mask.trans (hn.field.trans hn.cove_le)) (by rwa [Nat.cast_add])
  obtain ⟨f,hf,hs⟩ := add_menu hn.wing (hand n x) (hand n y) (z:Word (lo n))
    (Splice.cut (place n) (tip n) z - e) (by rwa [hand_lo hn,hand_lo hn])
      (by rw [hand_gap hn, hand_gap hn];exact eq_sub_iff_add_eq.mpr hh)
  refine ⟨(⟨e,he'⟩,⟨f,hf⟩),?_⟩
  rw [balance,hand_lo hn,hand_gap hn]
  exact hs

lemma face_sum (hn : Mature n) (he : (x:Word n)+y=z) :
    ∃ p : Receipt, face n x + face n y = settle n (face n z) p := by
  obtain ⟨p,hp⟩ := hand_sum hn he
  obtain ⟨e,he',hh⟩ := cut_sum le_rfl he (edge n)
  obtain ⟨f,hf,hs⟩ := add_menu (desk n).width_def (face n x) (face n y)
    (balance n (hand n z) p) (Splice.cut (edge n) n z - e)
    (by change (desk n).low _ + (desk n).low _ = _; rwa [face_low,face_low])
    (by change (desk n).high _ + (desk n).high _ = _
        rw [face_high,face_high]
        exact eq_sub_iff_add_eq.mpr hh)
  refine ⟨(p,⟨e,he'⟩,⟨f,hf⟩),?_⟩
  rw [settle,face_low,face_high]
  exact hs

lemma low_fixed (hn : Mature n) (hf : face n x = face n y) (hk : key n x = key n y) :
    (x:Word (cove n)) = (y:Word (cove n)) :=
  cast_ext hn.tip_end (cast_ext (place_tip _)
    (cast_ext (lo_place _) (face_lo hn hf) (congrArg Prod.fst hk))
    (face_gap hn hf)) (congrArg Prod.snd hk)

lemma flip_low (h : i ≤ n)
    (he : ((V-x).val:Word i) = ((V-y).val:Word i)) : (x:Word i) = (y:Word i) := by
  have hh := fixed_lower h V he
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_sub_cancel,sub_sub_cancel,
    show ((x:Word n).val:Word i) = (x:Word i) from bot_cast h x,
    show ((y:Word n).val:Word i) = (y:Word i) from bot_cast h y] at hh
  exact hh

end Erdos749.Narrows
