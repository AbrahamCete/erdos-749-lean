import Erdos749.DialPort

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}

def rail (p w : ℕ) := (range 2 ×ˢ range 8).image fun t =>
  ((p*t.1 + 2*p*(p*t.2) : ℕ) : Word w)

def slack (p w : ℕ) := rail p w ∪ (rail p w).image (-·)

lemma slack_size (p w : ℕ) : (slack p w).card ≤ 32 := by
  have hh : (rail p w).card ≤ 16 := card_image_le.trans (by simp)
  exact (card_union_le ..).trans (Nat.add_le_add hh (card_image_le.trans hh))

def unpack (p : ℕ) (x : Word w) : Point p := ((x.val%(2*p):ℕ),(x.val/(2*p):ℕ))

variable [Fact p.Prime]

lemma pay_digits {x : Point p} (hl : a < 2*p) (hh : b < 8*p)
    (hx : (a:ZMod p)=x.1) (hy : (b:ZMod p)=x.2) :
    ∃ r ∈ rail p w, ((a+2*p*b:ℕ) : Word w) = port w x + r := by
  have hp := Fact.out (p:=p.Prime) |>.pos
  refine ⟨_,mem_image.mpr ⟨(a/p,b/p),mem_product.mpr ⟨
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr hl),
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr hh)⟩,rfl⟩,?_⟩
  rw [port,← Nat.cast_add]
  apply congrArg (Nat.cast : ℕ → Word w)
  change a+2*p*b = (x.1.val+2*p*x.2.val)+(p*(a/p)+2*p*(p*(b/p)))
  rw [← hx,← hy,ZMod.val_natCast,ZMod.val_natCast]
  linear_combination -(Nat.mod_add_div a p) - 2*↑p*(Nat.mod_add_div b p)

lemma pay_word (x : Word w) (hd : 2^w ≤ 4*p) :
    ∃ r ∈ rail p w, x = port w (unpack p x) + r := by
  have hp := Fact.out (p:=p.Prime) |>.pos
  have hh : x.val/(2*p) < 8*p := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    have hu := Nat.pow_le_pow_left hd 2
    rw [← pow_mul,mul_comm w 2,pow_mul] at hu
    exact x.val_lt.trans_le (hu.trans (le_of_eq (by ring)))
  have ht := pay_digits (x:=unpack p x) (w:=w) (Nat.mod_lt x.val (by positivity)) hh rfl rfl
  rw [Nat.mod_add_div,ZMod.natCast_zmod_val] at ht
  exact ht

lemma pay_pair (x y : Point p) (w : ℕ) :
    ∃ r ∈ rail p w, port w x + port w y = port w (x+y) + r := by
  have hl : x.1.val + y.1.val < 2*p := by have := x.1.val_lt;have := y.1.val_lt;omega
  have hh : x.2.val + y.2.val < 8*p := by have := x.2.val_lt;have := y.2.val_lt;omega
  have ht := pay_digits (x:=x+y) (w:=w) hl hh (by simp) (by simp)
  rw [port,port,← Nat.cast_add,
    show number x + number y = x.1.val+y.1.val+2*p*(x.2.val+y.2.val) by unfold number;ring]
  exact ht

lemma pay (hd : 2^w ≤ 4*p) {x y : Point p} {z : Word w} (he : x+y=unpack p z) :
    ∃ r ∈ slack p w, ∃ s ∈ slack p w, port w x + r + (port w y + s) = z := by
  obtain ⟨u,hu,hu'⟩ := pay_word z hd
  obtain ⟨v,hv,hv'⟩ := pay_pair x y w
  rw [he] at hv'
  refine ⟨u,mem_union_left _ hu,-v,mem_union_right _ (mem_image_of_mem _ hv),?_⟩
  linear_combination hv' - hu'

end Erdos749.Dial
