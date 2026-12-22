import Erdos749.SoundReach

/-! Arithmetic data for the settled row. The initial row and every
reset use the same label width. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
open Power
variable {W : High} {T : Finset ℕ}


def scale (e : ℕ) := 2^(1002*e)
def lowError (e : ℕ) := 10 * Scale.error e

lemma scale_lower (e : ℕ) : e ≤ scale e :=
  (Nat.lt_two_pow_self (n:=e)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma scale_next (e : ℕ) : 2*scale e ≤ 2^(1002*(e+1)) :=
  Power.mul (le_refl (2^1)) (le_refl (scale e)) (by omega)

structure Active (B : Base e) (T : Finset ℕ) : Prop where
  start : 2048 ≤ e
  lo : scale e ≤ B.height
  hi : B.height ≤ 2*scale e
  large : ∀ i ∈ T, e ≤ i
  prime : ∀ i ∈ T, i.Prime ∨ ∃ j, i = 2^j
  form : B.f = chart T
  size : B.n = Power.length T
  safe : Erdos749.Reed.Safe B.E (Power.reserve B.height)
  loss : deficit B.R ≤ spent T
  light : Bright (Power.reserve B.height) e B.f (spent T) B.E B.a

lemma Active.solid (z : Active B T) : ∀ i ∈ T, 64 ≤ i :=
  fun i hi => (le_trans (by decide) z.start).trans (z.large i hi)

lemma Active.degree (z : Active B T) : B.height = load T := by
  rw [Base.height,z.form,chart_degree z.solid]

lemma Active.cover (z : Active B T) : Near B.n B.A B.A (lowError e) := by
  have hh : Seed (Power.reserve B.height) e B.f B.n B.A (spent T) :=
    ⟨z.start,B.R,inferInstance,inferInstance,B.E,B.c,B.a,B.st,z.safe,z.loss,z.light,rfl⟩
  have hs := spent_small z.large ((scale_lower e).trans (z.lo.trans z.degree.le))
  refine hh.panel.cover.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold tolerance lowError
  linarith

theorem starting (he : 2048 ≤ e) :
    ∃ B : Base e, B.height = scale e ∧ Active B {scale e} := by
  have hu := scale_lower e
  have hd : 64 ≤ scale e := (le_trans (by decide) he).trans hu
  obtain ⟨hf,hh⟩ := point_ok hd
  obtain ⟨R,_,_,H,D,⟨c⟩⟩ := field_chart hf
  have hs := field_safe D hf (reserved hd le_rfl)
  have hl := (field_deficit D.volume).le
  obtain ⟨a,ha⟩ := initiate D (reserve_clean _) hs he hh.ge
    (by rw [hh]; exact Nat.pow_le_pow_right (by decide) (by omega)) hl
  let B : Base e := ⟨R,_,_,H.read,D,c,a⟩
  refine ⟨B,hh,he,hh.ge,hh.le.trans (by omega),?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ hi => (mem_singleton.mp hi).symm ▸ hu
  · exact fun _ hi => Or.inr ⟨1002*e,mem_singleton.mp hi⟩
  · rw [chart,prod_singleton]
  · rw [Power.length,prod_singleton,← hh]
  · rw [show B.height = scale e from hh]
    exact hs
  · rw [spent,sum_singleton,← hh]
    exact hl
  · rw [show B.height = scale e from hh,spent,sum_singleton]
    rw [← show Scale.error _ = Scale.error _ from congrArg Scale.error hh]
    exact ha

end Erdos749.Sound
