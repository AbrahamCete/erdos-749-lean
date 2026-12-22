import Erdos749.SoundTrace

/-! The half-width saving in the later digit is kept even for the
immediate predecessor; at greater lag the prelist itself saves bits. -/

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

namespace Key


lemma price_le (g : V.Path V') (hv : v ≤ V.h) :
    V.price V'.B v ≤ 2^(V.h + V.lag V'/2 + 1300*e) := by
  have hc := g.correct
  have he := V.start
  have hh : max V.h (V.depthGap V'.B) ≤ V.h + V.lag V'/2 + 1 := by omega
  have hi : V.depthGap V'.B+(v-v/2) ≤ V.h+V.lag V'/2+1 := by omega
  have hm := Power.mul (show 69 ≤ (2:ℕ)^7 by decide) (le_refl (broad e)) le_rfl
  have hn := Power.mul (show 204 ≤ (2:ℕ)^8 by decide) (le_refl (amp e)) le_rfl
  have ht : overhang e V.h (V.depthGap V'.B) v ≤ 2^(V.h + V.lag V'/2 + 510*e) := by
    refine Power.add (s:=V.h + V.lag V'/2 + 509*e+32) ?_ ?_ (by omega)
    · exact Power.mul hm le_rfl (by unfold broad at hm; omega)
    · exact Power.mul (Power.mul hn le_rfl le_rfl) le_rfl (by omega)
  have hl := Power.many e
  unfold price
  refine Power.mul (Power.mul hl hl le_rfl) (Power.mul le_rfl ht le_rfl) ?_
  unfold budget
  omega

lemma sum_volume (s : V.Drawn S) (g : V.Path V') (hv : v ∈ V.oldRows V')
    (A : Finset (ZMod R)) (σ : ℕ → ZMod R) (u t : ℕ) :
    #(retained (V.trace V' A σ S u t) v) * V.widthAt v ≤
      2^(V.h + (3*V.lag V')/4 + 1400*e) := by
  have hh := (trace_volume s g hv A σ u t).trans (price_le g (min_le_right ..))
  calc
    _ ≤ #(retained (V.trace V' A σ S u t) v) * (65 * (2^(min v V.h) * 2^(v-V.h))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (span_le ..)))
    _ = #(retained (V.trace V' A σ S u t) v) * 2^(min v V.h) * (65 * 2^(v-V.h)) := by ring
    _ ≤ _ := by
      have := old_short g hv
      have := V.start
      exact Power.mul hh (Power.mul (show 65 ≤ (2:ℕ)^7 by decide) le_rfl le_rfl) (by omega)

lemma rows_card (V V' : Key e R) : #(V.oldRows V') ≤ 2^(507*e+1) := by
  have hs := V.delay
  have hh : V.h ≤ 2^(507*e) := V.step.max
  rw [oldRows,Nat.card_Ico,pow_succ]
  split <;> omega

lemma freight (s : V.Drawn S) (g : V.Path V') (A : Finset (ZMod R))
    (σ : ℕ → ZMod R) (u t : ℕ) :
    (∑ v ∈ V.oldRows V', #(retained (V.trace V' A σ S u t) v)*V.widthAt v) ≤
      2^(V.h + (3*V.lag V')/4 + 2000*e) := by
  apply (sum_le_card_nsmul _ _ _ (fun v hv => sum_volume s g hv A σ u t)).trans
  rw [smul_eq_mul]
  have := V.start
  exact Power.mul (rows_card V V') le_rfl (by omega)

lemma delay_floor (he : 2048 ≤ e) : 10000*e ≤ amp e := by
  have h : 10000*e ≤ 2^e := by
    induction e,he using Nat.le_induction with
    | base =>
      have : 10000*2048 ≤ (2:ℕ)^25 := by decide
      exact Power.relax this (by decide)
    | succ i hi ih => rw [pow_succ]; omega
  exact h

def tax (V V' : Key e R) := (amp e + V.lag V')/8
def fare (V V' : Key e R) := 2^(V.tax V' + e)

lemma tax_large (V V' : Key e R) : amp e ≤ 16 * V.tax V' := by
  have := delay_floor V.start
  have := V.start
  unfold tax
  omega

lemma span_period (hu : u ≤ V.h) : span V.h u ≤ V.s := by
  rcases hu.eq_or_lt with rfl|hu
  · exact (span_full _).le
  rw [span_partial hu]
  have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hu
  change _ ≤ 2^V.h-1
  omega

theorem tollgate (s : V.Drawn S) (g : V.Path V') (A : Finset (ZMod R))
    (σ : ℕ → ZMod R) (t : ℕ) (hu : amp e ≤ u) :
    (∑ v ∈ V.oldRows V', #(retained (V.trace V' A σ S u t) v)*V.widthAt v) *
      (8192*amp e*2^(u/2)) * V.fare V' ≤ V.jump V' * span V'.h u * 1 := by
  have hs := freight s g A σ u t
  have hn := Power.mul (Power.mul (show 8192 ≤ (2:ℕ)^13 by decide) (le_refl (amp e))
    le_rfl) (le_refl (2^(u/2))) le_rfl
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  have hh := Nat.mul_le_mul g.deep (span_ge V'.W.pos u)
  rw [← pow_add] at hh
  refine le_trans ?_ (hh.trans (by change 2*V.jump V'*(2*span V'.h u) ≤ _; exact le_of_eq (by ring)))
  have ht := delay_floor V.start
  have he := V.start
  refine Power.mul (show 4 ≤ (2:ℕ)^2 by decide) (Power.mul (Power.mul hs hn le_rfl)
    (le_refl (V.fare V')) le_rfl) ?_
  unfold tax
  omega

end Key

end Erdos749.Sound
