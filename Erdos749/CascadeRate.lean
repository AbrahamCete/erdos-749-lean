import Erdos749.CascadeStep

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Small polynomial inequalities suffice for all pairs of shell lengths.
The additive constant in the activation inequality is kept. -/

variable {k l D t U : ℕ} {s : State}

/-- Near equality can only occur at a ratio beyond the activation cut. -/
lemma Clock.compare (a : Clock) {R P Q : ℕ} (hl : 1 ≤ l)
    (hu : R ≤ D) (ha : a.Active k l)
    (hp : a.e*(P+D)+R*a.h+D ≤ a.e*(Q+R)+D*a.h) :
    P*l+R*k ≤ Q*l+D*k := by
  have he : a.h*l ≤ 1+a.e*(k+l) := ha
  have h₁ := Nat.mul_le_mul_left (D-R) he
  rw [Nat.sub_mul,Nat.sub_mul] at h₁
  have h₂ := Nat.mul_le_mul_right l hp
  have h₃ := Nat.mul_le_mul_left D hl
  have h₄ := Nat.mul_le_mul_right (1+a.e*(k+l)) hu
  have h₅ := Nat.mul_le_mul_right (a.h*l) hu
  apply le_of_mul_le_mul_left _ (show 0 < a.e from lt_of_lt_of_le (by decide) a.many)
  zify [h₄,h₅] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,show (0:ℤ) ≤ R by positivity]

lemma Clock.affordable (c : Clock) (hl : 1 ≤ l) (hk : l < k) (hm : 5 ≤ c.e)
    (hu : c.e+13 ≤ D) (ha : c.Active k l)
    (hp : c.e*(2*c.e+D+D)+(c.e+13)*c.h+D ≤ c.e*(c.h+(c.e+13))+D*c.h) :
    c.BottomRate D k l := by
  have he := c.compare (P := 2*c.e+D) (Q := c.h) hl hu ha hp
  rw [Clock.BottomRate,Nat.sub_mul,Nat.mul_sub]
  have := Nat.mul_le_mul_right k hm
  have := Nat.mul_le_mul_left D hk.le
  zify [*] at he ⊢
  linarith

namespace Level
variable (d : Level)

/-- Uniform payment in the near and far regimes. When the alphabet
of the next level activates, use its larger required weight here too. -/
structure Rates (D U : ℕ) (a : Clock) (J : ℕ := 1100) : Prop where
  room : d.R+J ≤ D
  pins : U+2*J+2*d.r ≤ 2*d.b
  far : U+2*J+2*d.R+d.c.e ≤ D+d.c.h
  near : a.e*(U+2*J+D+d.R+D)+d.R*a.h+D ≤ a.e*(d.c.h+d.b+d.R)+D*a.h

lemma pay_with {J : ℕ} (a : Clock) (hl : 1 ≤ l) (hk : l < k) (ha : a.Active k l)
    (h₁ : s.w k l + 3*k+t*k+k ≤ U*l+J*k) (h : d.Rates D U a J) :
    d.Pay D t s k l := by
  have h₂ : U*l+J*k+d.r*(exposure k l) ≤ d.b*(exposure k l) := by
    have h₀ : d.r+J ≤ d.b := by have := h.pins; omega
    unfold exposure
    split
    · nlinarith only [Nat.mul_le_mul_right l h.pins,
        Nat.mul_le_mul_right (k-l) h₀, Nat.sub_add_cancel hk.le,
        Nat.mul_le_mul_left (d.r+J) (Nat.sub_add_cancel hk.le).ge,
        Nat.mul_le_mul_left d.b (Nat.sub_add_cancel hk.le).le]
    · next hn =>
      have hh := Nat.mul_le_mul_left U (show 2*l ≤ k by omega)
      linarith only [Nat.mul_le_mul_right k h.pins,hh]
  have h₃ : U*l+J*k+d.r*exposure k l+d.c.e*(k+l)+d.b*k ≤
      d.b*exposure k l+d.c.h*l+D*(k-l) := by
    have he : D*(k-l)+D*l = D*k := by rw [← mul_add,Nat.sub_add_cancel hk.le]
    unfold exposure
    split
    · next hh =>
      have hx := a.compare (P := U+2*J+D+d.R) (Q := d.c.h+d.b) hl
        (le_trans (Nat.le_add_right _ _) h.room) ha h.near
      unfold R at hx
      linarith only [he,hx,Nat.mul_le_mul_left J hh.le]
    · next hh =>
      have hx := Nat.mul_le_mul_right l h.far
      have hm := Nat.mul_le_mul_right (k-2*l) h.room
      have he' : (k-2*l)+2*l = k := Nat.sub_add_cancel (by omega)
      have hd := congrArg (D*·) he'
      have hr := congrArg ((d.R+J)*·) he'
      unfold R at hx hm hr
      linarith only [he,hx,hm,hd,hr]
  unfold Pay excess
  rw [add_mul _ 1,one_mul]
  omega

lemma pay (a : Clock) (hl : 1 ≤ l) (hk : l < k) (ht : t ≤ 24)
    (ha : a.Active k l) (hw : s.w k l ≤ U*l+1000*k) (h : d.Rates D U a) :
    d.Pay D t s k l := by
  apply d.pay_with a hl hk ha _ h
  have := Nat.mul_le_mul_right k ht
  omega

end Level

end Erdos749.Cascade
