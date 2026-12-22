import Erdos749.AshStorage
import Erdos749.SprucePlan

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Spend the same logarithmic allowance on terminal arity and
on the sum of all the live displays.
-/

open Fir (height stage)

def fee (t : ℕ) := 2^36*t^2
def tiers (t : ℕ) := height t / fee t
def threshold (t : ℕ) := 2^(128*height t)

lemma tiers_min (ht : 64 ≤ t) : 5 ≤ tiers t := by
  apply (Nat.le_div_iff_mul_le (by unfold fee; positivity)).mpr
  have hh : 5*2^36*t ≤ 2^t := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ];omega
  rw [fee,Fir.height,stage]
  linarith only [Nat.mul_le_mul_right t hh,Nat.zero_le (t*2^t)]

lemma tiers_max (t : ℕ) : tiers t * fee t ≤ height t := Nat.div_mul_le_self ..

lemma no_waste (ht : 64 ≤ t) : height t ≤ 2*tiers t*fee t := by
  have hh : height t < (tiers t+1)*fee t :=
    (Nat.div_lt_iff_lt_mul (by unfold fee;positivity : 0 < fee t)).mp (Nat.lt_succ_self _)
  exact hh.le.trans (Nat.mul_le_mul_right _ (by have := tiers_min ht;omega))

lemma wide (ht : 64 ≤ t) : 5 ≤ height t :=
  (show 5 ≤ t by omega).trans (Nat.lt_two_pow_self.le.trans (Fir.lower (by omega)))

def town (ht : 64 ≤ t) : Canopy.Config :=
  ⟨2^(height t),tiers t,Nat.pow_le_pow_right (by decide : 0 < 2)
    (wide ht),⟨_,rfl⟩,(by decide : 1 ≤ 5).trans (tiers_min ht)⟩

def policy (ht : 64 ≤ t) (U : Code (height t) (height t) (bill t t)) :
    Plan (Cedar.boost (town ht)) where
  h := height t
  L := height t
  B := bill t t
  Q := 1
  qp := by decide
  pow := rfl
  code := U

theorem ceiling (ht : 64 ≤ t) (U : Code (height t) (height t) (bill t t)) :
    (policy ht U).cap ≤ threshold t := by
  apply Spruce.cap (P:=policy ht U) ((by decide : 1 ≤ 5).trans (wide ht)) le_rfl rfl
  let P := policy ht U
  have hm := tiers_min ht
  have hh : (Cedar.boost (town ht)).D = tiers t + 1 := rfl
  have hl : (Cedar.boost (town ht)).leaves ≤ 20*tiers t := by
    unfold Canopy.Config.leaves; omega
  have hu : P.rooms ≤ 2*tiers t := by
    rw [Plan.rooms,show P.Q=1 by rfl,Nat.div_one]; omega
  have hb : P.B ≤ fee t := (Nat.le_succ _).trans ((scratch_size ..).trans (total (by omega)))
  have hs : P.live ≤ fee t := space (by omega)
  apply (Nat.add_le_add (Nat.mul_le_mul hl hb) (Nat.mul_le_mul hu hs)).trans
  change _ ≤ 68*height t
  linarith only [tiers_max t,Nat.zero_le (height t)]

open Real in
theorem grid (ht : 64 ≤ t) (hg : threshold t ≤ g) {x : ℝ}
    (hx : x ≤ (height t:ℝ)*tiers t*log 2) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-exp (-x)) ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨U⟩ := coding (t:=t) (by omega) le_rfl
  apply Cedar.power_growth ((ceiling ht U).trans hg)
  have he : (town ht).R = 2^(height t*tiers t) := by
    change (2^(height t))^(tiers t) = _
    rw [←pow_mul]
  have hw : exp ((height t:ℝ)*tiers t*log 2) = (2:ℝ)^(height t*tiers t) := by
    rw [← Nat.cast_mul,← Real.log_pow,Real.exp_log (by positivity)]
  rw [Canopy.rate,he,sub_lt_sub_iff_left,exp_neg,←one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  have hu := (exp_le_exp.mpr hx).trans_eq hw
  push_cast
  linarith [(by positivity : 0 < (2:ℝ)^(height t*tiers t))]

end Erdos749.Ash
