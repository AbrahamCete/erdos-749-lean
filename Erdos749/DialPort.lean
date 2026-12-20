import Erdos749.DialArcCap

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}

open Harbor

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma lift_bound [DecidableEq B] (f : A → B) (hf : ∀ a b c d, f a + f b = f c + f d → a+b=c+d)
    {s t : Finset A} {k : ℕ} (h : Bound s t k) : Bound (s.image f) (t.image f) k := by
  intro z
  unfold mixed
  rcases (meet (s.image f) (t.image f) z).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty]; exact Nat.zero_le _
  obtain ⟨hl,hr⟩ := mem_meet.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hr
  apply le_trans _ (h (a+b))
  apply le_trans _ (card_image_le (f:=f))
  apply card_le_card
  intro y hy
  obtain ⟨hl,hr⟩ := mem_meet.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hl
  obtain ⟨d,hd,hd'⟩ := mem_image.mp hr
  have hh := hf a b c d (by rw [hb',hd',add_sub_cancel,add_sub_cancel])
  exact mem_image.mpr ⟨c,mem_meet.mpr ⟨hc,by rw [hh,add_sub_cancel_left];exact hd⟩,rfl⟩

lemma bound_shift {s t : Finset A} {k : ℕ} (h : Bound s t k) (x y : A) :
    Bound (Harbor.slide s x) (Harbor.slide t y) k :=
  fun z => (mixed_shift_le _ _ _ _ z).trans (h _)

def number (x : Point p) := x.1.val + 2*p*x.2.val

def port (w : ℕ) (x : Point p) : Word w := (number x : Word w)

variable [Fact p.Prime]

lemma number_lt (x : Point p) : number x < 2*p*p := by
  have h := Nat.mul_le_mul_left (2*p) (show x.2.val+1 ≤ p from x.2.val_lt)
  have := x.1.val_lt
  rw [mul_add,mul_one] at h
  unfold number
  omega

lemma sum_number {x y u v : Point p} (h : number x+number y = number u+number v) :
    x+y = u+v := by
  have decomp (a b : Point p) :
      number a + number b = a.1.val + b.1.val + 2*p*(a.2.val+b.2.val) := by
    unfold number; ring
  have lt (a b : Point p) : a.1.val + b.1.val < 2*p := by
    have := a.1.val_lt; have := b.1.val_lt;omega
  have hs := congrArg (· / (2*p)) h
  have hp := Fact.out (p := p.Prime) |>.pos
  rw [decomp,decomp,Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (lt ..),
    Nat.div_eq_of_lt (lt ..),zero_add,zero_add] at hs
  rw [decomp,decomp,hs] at h
  have he := Nat.add_right_cancel h
  apply Prod.ext
  · simpa only [Nat.cast_add,ZMod.natCast_zmod_val,Prod.fst_add,Prod.snd_add] using congrArg (Nat.cast : ℕ → ZMod p) he
  · simpa only [Nat.cast_add,ZMod.natCast_zmod_val,Prod.fst_add,Prod.snd_add] using congrArg (Nat.cast : ℕ → ZMod p) hs

lemma port_equal (hp : 2*p ≤ 2^w) (x y u v : Point p)
    (h : port w x + port w y = port w u + port w v) : x+y=u+v := by
  have ht := Nat.pow_le_pow_left hp 2
  rw [← pow_mul,mul_comm w 2,pow_mul] at ht
  have he (a b : Point p) : number a + number b < 4^w := by
    refine lt_of_lt_of_le ?_ ht
    nlinarith [number_lt a,number_lt b]
  rw [port,port,port,port,← Nat.cast_add,← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (he ..),Nat.mod_eq_of_lt (he ..)] at h
  exact sum_number h

end Erdos749.Dial
