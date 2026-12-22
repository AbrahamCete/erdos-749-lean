import Erdos749.DeltaCover

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ}

/-! A true line cuts the two chart curves in at most p² and p+1
parameters. This is also the pointwise mixed bound. -/

open Polynomial
variable {K : Type} [Field K]

def scalar (v u : V K) := v.x*u.x + v.y*u.y + v.z*u.z

def slash (v : V K) (p : ℕ) (i : Bool) : K[X] :=
  if i then C v.x * X + C v.y * X^p + C v.z * X^(p^2) + C v.z
  else C v.x + C v.y * X + C v.z * X^(p+1)

lemma slash_eval (v : V K) (p : ℕ) (i : Bool) (x : K) :
    (slash v p i).eval x = scalar v (curve p i x) := by
  cases i <;> simp [slash,curve,scalar,raw]
  ring

lemma slash_small (v : V K) (hp : 2 ≤ p) (i : Bool) : Low (deg p i) (slash v p i) := by
  have hx : Low 1 (X : K[X]) := by simp [Low]
  cases i
  · have hh : Low (p+1) ((X : K[X])^(p+1)) := by simp [Low]
    exact ((Low.constant _ _).add ((hx.up (by omega : 1 ≤ p+1)).scale _)).add (hh.scale _)
  have hy : Low (p^2) (X^p : K[X]) := by simp [Low]; nlinarith
  have hz : Low (p^2) (X^(p^2) : K[X]) := by simp [Low]
  exact ((((hx.up (by nlinarith : 1 ≤ p^2)).scale _).add (hy.scale _)).add
    (hz.scale _)).add (Low.constant _ _)

lemma slash_zero {v : V K} (hp : 2 ≤ p) (i : Bool) (he : slash v p i = 0) :
    v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  have hp₁ : 1 ≠ p := by omega
  have hq : p < p^2 := by nlinarith
  have hr : 1 < p^2 := by omega
  cases i
  · have h₁ := congrArg (fun P : K[X] => P.coeff 0) he
    have h₂ := congrArg (fun P : K[X] => P.coeff 1) he
    have h₃ := congrArg (fun P : K[X] => P.coeff (p+1)) he
    simp [slash,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C,show p ≠ 0 by omega] at h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have h₁ := congrArg (fun P : K[X] => P.coeff 1) he
  have h₂ := congrArg (fun P : K[X] => P.coeff p) he
  have h₃ := congrArg (fun P : K[X] => P.coeff (p^2)) he
  simp [slash,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C,hp₁,hq.ne,hq.ne',hr.ne,
    show p ≠ 0 by omega] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def row (a b c x y z : K) : V K :=
  ⟨x+y+z,x*a+y*b+z*c,x*a^2+y*b^2+z*c^2⟩

lemma scalar_row (a b c x y z : K) (v : V K) :
    scalar (row a b c x y z) v = x*v.see a+y*v.see b+z*v.see c := by
  simp only [scalar,row,V.see]; ring

lemma slash_ne {a b c x y z : K} (hp : 2 ≤ p) (i : Bool)
    (hab : a ≠ b) (hac : a ≠ c) (hx : x ≠ 0) : slash (row a b c x y z) p i ≠ 0 := by
  intro he
  obtain ⟨h₁,h₂,h₃⟩ := slash_zero hp i he
  have hz := scalar_row a b c x y z (axis b c)
  rw [scalar,h₁,h₂,h₃,see_axis,see_axis,see_axis] at hz
  have : x*((a-b)*(a-c)) = 0 := by simpa using hz.symm
  exact mul_ne_zero hx (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) this

end Erdos749.Delta
