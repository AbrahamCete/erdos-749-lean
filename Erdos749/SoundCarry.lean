import Erdos749.SoundMeter

/-! A bounded list of carries for two levels. In particular a long
suffix on the larger word is *not* paid at its full length. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}


def choices (m n t : ℕ) := (range (n*m)).filter fun r => r ≡ t [MOD m]

lemma mem_choices : a ∈ choices m n t ↔ a < n*m ∧ a ≡ t [MOD m] := by simp [choices]

lemma choices_le (hm : 0 < m) (n t : ℕ) : #(choices m n t) ≤ n := by
  conv_rhs => rw [← card_range n]
  refine card_le_card_of_injOn (fun a => a/m) ?_ ?_
  · intro a ha
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (mem_choices.mp ha).1)
  · intro a ha b hb he
    have hu : a%m = b%m := (mem_choices.mp ha).2.trans (mem_choices.mp hb).2.symm
    rw [← Nat.mod_add_div a m,← Nat.mod_add_div b m,show a/m=b/m from he,hu]

lemma two_choices {x y : ℕ} (ha : a < m) (hb : b < m) (hx : x ≡ a [MOD m])
    (hy : y ≡ b [MOD m]) (ht : x+y=t) : a+b ∈ choices m 2 t := by
  rw [← ht]
  exact mem_choices.mpr ⟨by omega,(hx.add hy).symm⟩

lemma digit_lt {z b : ℕ} (hm : 0 < m) (hk : k ≤ 64) :
    turn m z b + k*m < 65*m := by
  have hh := Nat.mul_le_mul_right m hk
  have := turn_lt hm z b
  omega

lemma residual (hm : 0 < m) (ha : a < m) (hb : b < 65*m)
    (ht : a + k*m + b = t) :
    a+b ∈ choices m 66 t ∧ (t-(a+b))/m = k := by
  have hh : t = a+b+m*k := by rw [← ht,mul_comm m]; omega
  rw [hh]
  exact ⟨mem_choices.mpr ⟨by omega,(show a+b +m*k ≡ a+b [MOD m] from
    Nat.add_mul_mod_self_left ..).symm⟩,by rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hm]⟩

lemma take_low (hm : 0 < m) (ht : a+m*x+(b+m*y)=t) : (t-(a+b))/m = x+y := by
  rw [show t = a+b+m*(x+y) by rw [← ht]; ring,Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ hm]

lemma quotient (hm : 0 < m) (hx : x ≤ t) (ha : x%m=a) (hb : (t-x)%m=b) :
    x/m+(t-x)/m=(t-(a+b))/m := by
  apply Eq.symm
  apply take_low hm
  rw [← ha,← hb,Nat.mod_add_div,Nat.mod_add_div]
  omega

lemma fill (ha : a < m) (hb : b < m) (hx : a+m*x + (b+m*y) = t) :
    b=turn m t a := by
  apply Eq.symm
  rw [turn_iff ha hb,← hx,show a+m*x+(b+m*y)=a+b+m*(x+y) by ring]
  exact (show a+b+m*(x+y) ≡ a+b [MOD m] from Nat.add_mul_mod_self_left ..).symm

end Erdos749.Sound
