import Erdos749.ShoalBinary

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Dial

def trackFee (p w : ℕ) := (range 4 ×ˢ range 4).image fun t =>
  ((p*t.1 + 2^w*(p*t.2) : ℕ) : Word w)

def taps (p w : ℕ) := trackFee p w ∪ (trackFee p w).image (-·)

lemma taps_size (p w : ℕ) : (taps p w).card ≤ 32 := by
  have hh : (trackFee p w).card ≤ 16 := card_image_le.trans (by simp)
  exact (card_union_le ..).trans (Nat.add_le_add hh (card_image_le.trans hh))

def breakUp (p : ℕ) (x : Word w) : Point p := ((x.val%(2^w):ℕ),(x.val/(2^w):ℕ))

variable [Fact p.Prime]

lemma pay_digits {x : Point p} (hl : a < 4*p) (hh : b < 4*p)
    (hx : (a:ZMod p)=x.1) (hy : (b:ZMod p)=x.2) :
    ∃ r ∈ trackFee p w, ((a+2^w*b:ℕ) : Word w) = write w x + r := by
  have hp := Fact.out (p:=p.Prime) |>.pos
  refine ⟨_,mem_image.mpr ⟨(a/p,b/p),mem_product.mpr ⟨
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr hl),
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr hh)⟩,rfl⟩,?_⟩
  rw [write,← Nat.cast_add]
  apply congrArg (Nat.cast : ℕ → Word w)
  change a+2^w*b = (x.1.val+2^w*x.2.val)+(p*(a/p)+2^w*(p*(b/p)))
  rw [← hx,← hy,ZMod.val_natCast,ZMod.val_natCast]
  linear_combination -(Nat.mod_add_div a p) - (2:ℕ)^w*(Nat.mod_add_div b p)

lemma pay_word (x : Word w) (hd : 2^w ≤ 4*p) :
    ∃ r ∈ trackFee p w, x = write w (breakUp p x) + r := by
  have hp := Fact.out (p:=p.Prime) |>.pos
  have hh : x.val/(2^w) < 4*p := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact x.val_lt.trans_le (by rw [show 4^w=2^w*2^w by rw [← mul_pow];rfl];gcongr)
  have ht := pay_digits (w:=w) (x:=breakUp p x) ((Nat.mod_lt x.val (by positivity)).trans_le hd) hh rfl rfl
  rw [Nat.mod_add_div,ZMod.natCast_zmod_val] at ht
  exact ht

lemma pay_pair (x y : Point p) (w : ℕ) :
    ∃ r ∈ trackFee p w, write w x + write w y = write w (x+y) + r := by
  have hl : x.1.val + y.1.val < 4*p := by have := x.1.val_lt;have := y.1.val_lt;omega
  have hh : x.2.val + y.2.val < 4*p := by have := x.2.val_lt;have := y.2.val_lt;omega
  have ht := pay_digits (x:=x+y) (w:=w) hl hh (by simp) (by simp)
  rw [write,write,← Nat.cast_add,
    show digits w x + digits w y = x.1.val+y.1.val+2^w*(x.2.val+y.2.val) by unfold digits;ring]
  exact ht

lemma settle (hd : 2^w ≤ 4*p) {x y : Point p} {z : Word w} (he : x+y=breakUp p z) :
    ∃ r ∈ taps p w, ∃ s ∈ taps p w, write w x + r + (write w y + s) = z := by
  obtain ⟨u,hu,hu'⟩ := pay_word z hd
  obtain ⟨v,hv,hv'⟩ := pay_pair x y w
  rw [he] at hv'
  refine ⟨u,mem_union_left _ hu,-v,mem_union_right _ (mem_image_of_mem _ hv),?_⟩
  linear_combination hv' - hu'

end Erdos749.Shoal
