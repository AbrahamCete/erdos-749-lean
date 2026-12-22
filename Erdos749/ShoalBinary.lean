import Erdos749.ShoalRoll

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

def digits (w : ℕ) (x : Point p) := x.1.val + 2^w*x.2.val

def write (w : ℕ) (x : Point p) : Word w := (digits w x : Word w)

variable [Fact p.Prime]

lemma digits_lt (hp : 2*p ≤ 2^w) (x : Point p) : digits w x < 2^w*p := by
  have h := Nat.mul_le_mul_left (2^w) (show x.2.val+1 ≤ p from x.2.val_lt)
  have := x.1.val_lt
  rw [mul_add,mul_one] at h
  unfold digits
  omega

lemma sum_digits (hp : 2*p ≤ 2^w) {x y u v : Point p} (h : digits w x+digits w y = digits w u+digits w v) :
    x+y = u+v := by
  have decomp (a b : Point p) :
      digits w a + digits w b = a.1.val + b.1.val + 2^w*(a.2.val+b.2.val) := by
    unfold digits; ring
  have lt (a b : Point p) : a.1.val + b.1.val < 2^w := by
    have := a.1.val_lt; have := b.1.val_lt;omega
  have hs := congrArg (· / (2^w)) h
  rw [decomp,decomp,Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (lt ..),
    Nat.div_eq_of_lt (lt ..),zero_add,zero_add] at hs
  rw [decomp,decomp,hs] at h
  have he := Nat.add_right_cancel h
  apply Prod.ext
  · simpa only [Nat.cast_add,ZMod.natCast_zmod_val,Prod.fst_add,Prod.snd_add] using congrArg (Nat.cast : ℕ → ZMod p) he
  · simpa only [Nat.cast_add,ZMod.natCast_zmod_val,Prod.fst_add,Prod.snd_add] using congrArg (Nat.cast : ℕ → ZMod p) hs

lemma write_equal (hp : 2*p ≤ 2^w) (x y u v : Point p)
    (h : write w x + write w y = write w u + write w v) : x+y=u+v := by
  have he (a b : Point p) : digits w a + digits w b < 4^w := by
    rw [show 4^w = 2^w*2^w by rw [← mul_pow]; rfl]
    have := Nat.mul_le_mul_left (2^w) hp
    nlinarith [digits_lt hp a,digits_lt hp b]
  rw [write,write,write,write,← Nat.cast_add,← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (he ..),Nat.mod_eq_of_lt (he ..)] at h
  exact sum_digits hp h

end Erdos749.Shoal
