import Erdos749.JuniperCompress

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Plug the CRT codes into the unchanged field, clock and
joint-translation machinery of Cedar. -/

open Real

def Attain (g : ℕ) (u : ℝ) :=
  ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-1/exp u) ≤ ((Erdos749.box A N).card : ℝ)

def Bridge (j k : ℕ) :=
  ∀ᶠ r : ℕ in atTop, ∀ g ≥ 2^(128*r^j), Attain g ((r:ℝ)^k * log 2)

lemma height (hr : 8 ≤ r) (d : ℕ) : 8 ≤ depth r d :=
  hr.trans (Nat.le_self_pow (by omega) _)

lemma broad (hr : 8 ≤ r) (d : ℕ) : 8 ≤ bill r d :=
  hr.trans (Nat.le_self_pow (by omega) _)

def town (d r : ℕ) (hr : 8 ≤ r) : Canopy.Config :=
  ⟨2^(depth r d),depth r d,Nat.pow_le_pow_right (by decide : 0 < 2)
    ((by decide : 5 ≤ 8).trans (height hr d)), ⟨_,rfl⟩,(by decide : 1 ≤ 8).trans (height hr d)⟩

def policy (hr : 8 ≤ r) (U : Code (limit r d) (depth r d) (2*bill r d)) :
    Plan (Cedar.boost (town d r hr)) where
  h := depth r d
  L := limit r d
  B := 2*bill r d
  Q := bill r d
  qp := (by decide : 0 < 8).trans_le (broad hr d)
  pow := rfl
  code := U

lemma balanced (hr : 8 ≤ r) (U : Code (limit r d) (depth r d) (2*bill r d)) :
    Balance (policy hr U) (r^d) := by
  have hh := height hr d
  have hb := broad hr d
  constructor <;> simp only [policy,Cedar.boost,town]
  · omega
  · omega
  · omega
  · exact depth_eq r d
  · rw [depth_eq];exact Nat.le_mul_of_pos_left _ (by positivity)
  · exact le_rfl
  · exact (bill_eq r d).ge

lemma cap (hr : 8 ≤ r) (U : Code (limit r d) (depth r d) (2*bill r d)) :
    (policy hr U).cap ≤ 2^(128*r^(5*d+44)) := by
  apply (balanced hr U).cap.trans_eq
  simp only [policy,depth,bill,mul_assoc,←pow_add]
  ring_nf

lemma amount (hr : 8 ≤ r) :
    1/2-1/exp ((r:ℝ)^(6*d+44)*log 2) < Canopy.rate (town d r hr) := by
  have hh : (town d r hr).R = 2^(r^(6*d+44)) := by
    change (2^(depth r d))^(depth r d) = _
    rw [depth,←pow_mul,←pow_add]
    ring_nf
  rw [Canopy.rate,hh,sub_lt_sub_iff_left]
  have hw : exp ((r:ℝ)^(6*d+44)*log 2) = (2:ℝ)^(r^(6*d+44)) := by
    rw [← Nat.cast_pow,← Real.log_pow,Real.exp_log (by positivity)]
  rw [hw]
  push_cast
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith [(by positivity : 0 < (2:ℝ)^(r^(6*d+44)))]

theorem transfer (hd : 11 ≤ d) : Bridge (5*d+44) (6*d+44) := by
  unfold Bridge
  filter_upwards [coding hd,eventually_ge_atTop 8] with r h hr
  obtain ⟨U⟩ := h
  exact fun g hg => Cedar.power_growth ((cap hr U).trans hg) (amount hr)

end Erdos749.Juniper
