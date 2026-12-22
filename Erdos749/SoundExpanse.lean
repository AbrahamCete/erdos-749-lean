import Erdos749.SoundCanvas

/-! Separate prices for distant levels, short levels, and suffixes. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}

def arm (e u : ℕ) := if u < 32*gap e then 1 else gap e
def tailArm (e u : ℕ) := if u < 8*amp e then 1 else u/8

lemma arm_pos (e u : ℕ) : 0 < arm e u := by unfold arm; split; decide; exact gap_pos _

lemma tailArm_pos (e u : ℕ) : 0 < tailArm e u := by
  have ha : 0 < amp e := Nat.two_pow_pos _
  unfold tailArm
  split <;> omega

lemma fare_pair (hn : n ≤ 2) {k : ℕ} (a b : ℕ) :
    fare b a n k ≤ 1056 * ((b+8448*a^2)/k) + 4 := by
  have hc : 4*bulk a n ≤ 8448*a^2 := by
    refine le_trans (b:=4*(528*2^2*a^2)) ?_ (le_of_eq (by ring))
    unfold bulk
    gcongr
  calc
    _ ≤ 2*((b+8448*a^2)/k * 2 * (2*(2*66))) + 2*2 := by unfold fare; gcongr
    _ = _ := by ring

lemma solo_bill (he : 64 ≤ e) (hu : u ≤ 2^(507*e)) (hn : n ≤ 2) :
    fare (credit e u) (amp e) n (arm e u) ≤ soloPrice e := by
  have ha : (amp e)^2 ≤ gap e := by
    rw [amp,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc := (margin_le he).trans (show 2^(2*e) ≤ gap e from
    Nat.pow_le_pow_right (by decide) (by omega))
  have hd : gap e ≤ 2^(263*e) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp := gap_pos e
  have hf : (credit e u + 8448*(amp e)^2)/arm e u ≤ 9000*2^(263*e) := by
    unfold arm credit
    split
    · rw [Nat.div_one]; omega
    · apply (Nat.div_le_iff_le_mul_add_pred hp).mpr
      have hh : 2^(263*e)*gap e = 2^(507*e) := by
        rw [gap,← pow_add]; congr 1; omega
      rw [mul_comm (gap e) (9000*_ ),mul_assoc,hh]
      have he' : gap e ≤ 2^(507*e) := Power.relax hd (by omega)
      omega
  apply (fare_pair hn _ _).trans
  rw [soloPrice,pow_add]
  have := Nat.one_le_two_pow (n:=263*e)
  omega

lemma suffix_bill (he : 64 ≤ e) (u : ℕ) (hn : n ≤ 2) :
    fare (credit e u) (amp e) n (tailArm e u) ≤ tailPrice e := by
  have ha : (amp e)^2 = 2^(2*e) := by rw [amp,← pow_mul,mul_comm]
  have hc := margin_le he
  have hd : amp e ≤ 2^(2*e) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < amp e := Nat.two_pow_pos _
  have hf : (credit e u + 8448*(amp e)^2)/tailArm e u ≤ 9000*2^(2*e) := by
    unfold tailArm credit
    split
    · rw [Nat.div_one]; omega
    · have hq : 0 < u/8 := by omega
      have hl := Nat.mul_le_mul_right (u/8) (Nat.one_le_two_pow (n:=2*e))
      have hh := Nat.mul_le_mul_left (2^(2*e)) (show 1 ≤ u/8 by omega)
      apply (Nat.div_le_iff_le_mul_add_pred hq).mpr
      rw [mul_comm (u/8) (9000*_),mul_assoc]
      omega
  apply (fare_pair hn _ _).trans
  rw [tailPrice,pow_add]
  have := Nat.one_le_two_pow (n:=2*e)
  omega

lemma joint_bill (he : 64 ≤ e) (hn : n ≤ 2^(122*e)) :
    localFare (broad e) (amp e) n (gap e) ≤ roundPrice e := by
  have h₁ : 4 * bulk (amp e) n ≤ broad e := by
    unfold bulk broad
    rw [sq,sq]
    exact Power.mul (show 4 ≤ 2^2 by decide)
      (Power.mul (Power.mul (show 528 ≤ 2^10 by decide) (Power.mul hn hn le_rfl) le_rfl)
        (Power.mul (le_rfl : amp e ≤ 2^e) le_rfl le_rfl) le_rfl) (by omega)
  have h₂ : n ≤ gap e := Power.relax hn (by omega)
  have h₃ : gap e ≤ broad e := Nat.pow_le_pow_right (by decide) (by omega)
  have h₄ : (broad e+1+1)/gap e*n ≤ broad e+1+1 :=
    (Nat.mul_le_mul_left _ h₂).trans (Nat.div_mul_le_self _ _)
  have h₅ : roundPrice e = broad e * 2^24 := by
    rw [roundPrice,broad,← pow_add]
  have hh : 1 ≤ broad e := Nat.one_le_two_pow
  unfold localFare
  rw [h₅]
  linarith

end Erdos749.Sound
