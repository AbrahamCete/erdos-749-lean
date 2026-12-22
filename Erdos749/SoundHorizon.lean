import Erdos749.SoundExposure

/-! A finite context for exposing a whole new block. The number of
tests is exponential only in the initial degree. -/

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


def horizon (e : ℕ) := 2^(110*scale e)

lemma amp_le (e : ℕ) : amp e ≤ scale e := Nat.pow_le_pow_right (by decide) (by omega)

lemma height_le (V : Key e R) : V.h ≤ scale e :=
  Power.relax V.step.max (by omega)

lemma Key.shorter (g : V.Path V') :
    V.C.n ≤ tierMax e :=
  (Nat.le_of_dvd V'.B.pos g.low.dvd).trans
    ((Nat.le_of_dvd V'.C.pos V'.step.low.dvd).trans g.small)

lemma Key.high_limit (hA : Ballast e R c A) (hh : V.C.n ≤ tierMax e)
    (hu : V.Slot u w) : V.size u w ≤ 2^(103*scale e+1) := by
  have hw := hu.short.le.trans (amp_le e)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V.ℓ (Key.span_period hu.high)))
  rw [V.multiplier]
  exact Power.mul (Power.mul hh hA.upper le_rfl) le_rfl (by omega)

lemma Key.local_limit (hA : Ballast e R c A) (hh : V.C.n ≤ tierMax e)
    (hu : V.Slot u w) (hx : x ∈ V.shell A σ S u w) : x < 2^(110*scale e-1) := by
  have hs : 2048 ≤ scale e := V.start.trans (scale_lower e)
  exact (slip_range hx).2.trans_le (Power.mul (show 65 ≤ 2^7 by decide)
    (Key.high_limit hA hh hu) (by omega))

lemma Key.time_limit (g : V.Path V') (hA : Ballast e R c A) (hu : V'.Slot u w)
    (hx : x ∈ V'.shell A τ S u w) (hy : y ∈ V.older V' A σ S) : x+y < horizon e := by
  obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
  have h₁ := Key.local_limit hA g.small hu hx
  have h₂ := Key.local_limit hA (Key.shorter g) (slot (old_level hv)) hy
  have hs : 2048 ≤ scale e := V.start.trans (scale_lower e)
  have he : 2^(110*scale e-1) * 2 = horizon e := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]; rfl
  omega

abbrev Context (V : Key e R) (n : ℕ) :=
  Fin n × ↥(Icc (amp e) V.h) × Fin (horizon e)

lemma context_size (V : Key e R) (hn : n ≤ 2^(497*e+1)) :
    Fintype.card (Context V n) ≤ 2^(112*scale e) := by
  simp only [Context,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.card_Icc]
  have hu : V.h+1-amp e ≤ 2^(507*e+1) := by
    have hh : V.h ≤ 2^(507*e) := V.step.max
    rw [pow_succ]; have := Nat.one_le_two_pow (n:=507*e); omega
  have hr : 10000*e ≤ scale e := (Key.delay_floor V.start).trans (amp_le e)
  have he := V.start
  exact Power.mul hn (Power.mul hu (le_refl (horizon e)) le_rfl) (by omega)

lemma context_log (V : Key e R) (hn : n ≤ 2^(497*e+1)) :
    Real.log (Fintype.card (Context V n)) ≤ 112 * (scale e:ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card (Context V n)) with hh | hh
  · rw [hh,Nat.cast_zero,Real.log_zero]; positivity
  have ht : (Fintype.card (Context V n):ℝ) ≤ 2^(112*scale e) := by
    exact_mod_cast context_size V hn
  refine (Real.log_le_log (by positivity) ht).trans ?_
  rw [Real.log_pow,Nat.cast_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) (scale e))]

end Erdos749.Sound
