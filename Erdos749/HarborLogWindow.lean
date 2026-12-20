import Erdos749.HarborUpper

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}
variable {F : State} {η : ℝ}

lemma log_four : 1 < log 4 ∧ log 4 < 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

lemma in_window (ht : 0 < t) (hn : 8 ≤ n) (hw : n ∈ window t) :
    (n:ℝ) ≤ log t ∧ log t ≤ (n:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hw
  have ha : (4:ℝ)^n ≤ (t:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 4) hu).trans
      (Nat.pow_log_le_self _ ht.ne')
  have hb : (t:ℝ) ≤ (4:ℝ)^(n+4) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) t).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega : (Nat.log 4 t).succ ≤ n+4))
  have ha' := log_le_log (by positivity) ha
  have hb' := log_le_log (by positivity) hb
  rw [log_pow] at ha' hb'
  push_cast at hb'
  have hn' : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  constructor <;> nlinarith [log_four.1, log_four.2]

lemma eventual_window {Z : ℕ → Prop} (h : ∀ᶠ n in atTop, Z n) :
    ∀ᶠ t in atTop, ∀ n ∈ window t, Z n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (4^(m+3))] with t ht n hw
  have hl := (mem_Icc.mp hw).1
  have hh := Nat.le_log_of_pow_le (by decide) ht
  exact hm n (by omega)

def tempo (x : ℝ) := x / log x

def refined (x : ℝ) := x * (log (log x))^2 / (log x)^2

lemma log_pair {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) (hy : y ≤ x^2) :
    1 ≤ log x ∧ log x ≤ log y ∧ log y ≤ 2*log x := by
  refine ⟨log_four.1.le.trans (log_le_log (by norm_num) (by linarith)),
    log_le_log (by linarith) hxy, ?_⟩
  have h := log_le_log (by linarith : 0 < y) hy
  rw [log_pow, Nat.cast_ofNat] at h
  exact h

lemma tempo_pair {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) (hy : y ≤ x^2) :
    tempo x ≤ 2*tempo y := by
  obtain ⟨ha,hb,hc⟩ := log_pair hx hxy hy
  have hp : 0 < log x := by linarith
  have hq : 0 < log y := by linarith
  rw [tempo, tempo, ← mul_div_assoc, div_le_div_iff₀ hp hq]
  nlinarith

lemma refined_pair {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) (hy : y ≤ x^2) :
    refined x ≤ 4*refined y := by
  obtain ⟨ha,hb,hc⟩ := log_pair hx hxy hy
  have hp : 0 < log x := by linarith
  have hq : 0 < log y := by linarith
  have hs : log (log x) ≤ log (log y) := log_le_log hp hb
  rw [refined, refined, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul hxy (pow_le_pow_left₀ (log_nonneg ha) hs 2)
    (sq_nonneg _) (by linarith : 0 ≤ y)
  apply (mul_le_mul he (pow_le_pow_left₀ hq.le hc 2)
    (sq_nonneg _) (by nlinarith [sq_nonneg (log (log y))] : 0 ≤ y * (log (log y))^2)).trans
  exact le_of_eq (by ring)


def Pace (A : Set ℕ) (rate : ℝ → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, (sumRep A t : ℝ) ≤ K * rate (log t)

theorem pace {rate : ℝ → ℝ} {K D : ℝ} (hK : 0 < K) (hD : 0 < D)
    (h : ∀ {x y : ℝ}, 8 ≤ x → x ≤ y → y ≤ x^2 → rate x ≤ D*rate y)
    (hp : ∀ᶠ i in atTop, ∀ z, (price F i z : ℝ) ≤ K*rate i) :
    Pace (pile F) rate := by
  refine ⟨136*(K*D), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventual_window (eventually_ge_atTop 8),
    eventual_window hp] with t ht he hg
  have hw : ∀ i ∈ window t, (price F i t : ℝ) ≤ (K*D)*rate (log t) := by
    intro i hi
    have hu := he i hi
    obtain ⟨ha,hb⟩ := in_window ht hu hi
    rw [mul_assoc]
    exact (hg i hi _).trans (mul_le_mul_of_nonneg_left (h (by exact_mod_cast hu) ha hb) hK.le)
  have ht' : Nat.log 4 t ∈ window t := mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [mul_assoc]
  exact charge_bound ((Nat.cast_nonneg _).trans (hw _ ht')) hw

theorem charge_log {K : ℝ} (hK : 0 < K)
    (hp : ∀ᶠ i in atTop, ∀ z, (price F i z : ℝ) ≤ K*tempo i) :
    Pace (pile F) tempo := pace hK (by norm_num) tempo_pair hp

theorem charge_refined {K : ℝ} (hK : 0 < K)
    (hp : ∀ᶠ i in atTop, ∀ z, (price F i z : ℝ) ≤ K*refined i) :
    Pace (pile F) refined := pace hK (by norm_num) refined_pair hp

end Erdos749.Harbor
