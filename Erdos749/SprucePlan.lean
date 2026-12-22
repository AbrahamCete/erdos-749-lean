import Erdos749.SpruceBudget

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Spruce
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Increasing the two independent exponents separately brings their
sum arbitrarily close to twice the larger one. -/

open Real

lemma broad (hr : j+16 ≤ r) : 5 ≤ r^(j+16) :=
  (by omega : 5 ≤ r).trans (Nat.le_self_pow (by omega) _)

lemma deep (hj : 17 ≤ j) (hr : j+16 ≤ r) : 5 ≤ r^(j-10) :=
  (by omega : 5 ≤ r).trans (Nat.le_self_pow (by omega) _)

def town (hj : 17 ≤ j) (hr : j+16 ≤ r) : Canopy.Config :=
  ⟨2^(r^(j+16)),r^(j-10),Nat.pow_le_pow_right (by decide : 0 < 2)
    (broad hr),⟨_,rfl⟩,(by decide : 1 ≤ 5).trans (deep hj hr)⟩

def policy (hj : 17 ≤ j) (hr : j+16 ≤ r)
    (U : Code (r^(j+16)) (r^(j+16)) (r^24)) : Plan (Cedar.boost (town hj hr)) where
  h := r^(j+16)
  L := r^(j+16)
  B := r^24
  Q := 1
  qp := by decide
  pow := rfl
  code := U

theorem price (hj : 17 ≤ j) (hr : j+16 ≤ r) (U : Code (r^(j+16)) (r^(j+16)) (r^24)) :
    (policy hj hr U).cap ≤ 2^(128*r^(j+16)) := by
  apply cap (P:=policy hj hr U) ((by decide : 1 ≤ 5).trans (broad hr)) le_rfl rfl
  exact (ceiling (P:=policy hj hr U) (deep hj hr) rfl rfl (r:=r) (by omega) rfl
    (space (by omega) hr)).trans_eq (by
      change 68*(r^(j-10)*r^26) = 68*r^(j+16)
      rw [←pow_add,show j-10+26=j+16 by omega])

lemma amount (hj : 17 ≤ j) (hr : j+16 ≤ r) :
    1/2-1/exp ((r:ℝ)^(2*j+6)*log 2) < Canopy.rate (town hj hr) := by
  have hh : (town hj hr).R = 2^(r^(2*j+6)) := by
    change (2^(r^(j+16)))^(r^(j-10)) = _
    rw [←pow_mul,←pow_add,show j+16+(j-10)=2*j+6 by omega]
  rw [Canopy.rate,hh,sub_lt_sub_iff_left]
  have hw : exp ((r:ℝ)^(2*j+6)*log 2) = (2:ℝ)^(r^(2*j+6)) := by
    rw [← Nat.cast_pow,← Real.log_pow,Real.exp_log (by positivity)]
  rw [hw]
  push_cast
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith [(by positivity : 0 < (2:ℝ)^(r^(2*j+6)))]


theorem transfer (hj : 17 ≤ j) : Juniper.Bridge (j+16) (2*j+6) := by
  unfold Juniper.Bridge
  filter_upwards [coding hj,eventually_ge_atTop (j+16)] with r h hr
  obtain ⟨U⟩ := h
  exact fun g hg => Cedar.power_growth ((price hj hr U).trans hg) (amount hj hr)

variable {α : ℝ}

/-- The cap is fixed once g is fixed. The loss is still a positive
power, but for α > 1 its exponent decays faster than any power of 1/g. -/
theorem improved (h0 : 0 ≤ α) (ha : α < 2) :
    ∀ᶠ g : ℕ in atTop, ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-exp (-(log g)^α)) ≤
        ((Erdos749.box A N).card : ℝ) := by
  have hp : 0 < 2 - α := by linarith
  obtain ⟨u,hu⟩ := exists_nat_gt ((16*α-6)/(2-α))
  let j := u+17
  have hj : 17 ≤ j := by omega
  have hh : ((j+16:ℕ):ℝ)*α < ((2*j+6:ℕ):ℝ) := by
    have he := (div_lt_iff₀ hp).mp hu
    unfold j
    push_cast
    linarith
  simpa only [Attain,Real.exp_neg,one_div] using
    (transfer hj).all (by omega) h0 hh

end Erdos749.Spruce
