import Erdos749.CedarScale

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

open Real

variable {c : Config} {S T : Shell c} {l u v : Leaf} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Uniform all-cap statement, with natural logarithms. A genuine
power of log g replaces the earlier log log g in the exponent. -/

def entry (k : ℕ) := 2^(128*k^147)

lemma tune (hk : 294 ≤ k) (hn : entry k ≤ n) :
    ∃ R ≥ k, entry R ≤ n ∧ n < 2^(256*R^147) := by
  let F (i : ℕ) := entry i ≤ n
  let R := Nat.findGreatest F (n+1)
  have excess (j : ℕ) (hj : F j) : j < n := by
    have hh := Nat.lt_two_pow_self (n:=128*j^147)
    have he : j ≤ j^147 := Nat.le_self_pow (by decide) _
    unfold F entry at hj
    omega
  have hh : k ≤ n+1 := by have := excess k hn;omega
  have hr : F R := Nat.findGreatest_spec (P:=F) hh hn
  have hR : k ≤ R := Nat.le_findGreatest (P:=F) hh hn
  refine ⟨R,hR,hr,?_⟩
  have hj : ¬ F (R+1) := Nat.findGreatest_is_greatest (P:=F) (n:=n+1)
    (Nat.lt_succ_self R) (by have := excess R hr;omega)
  apply (lt_of_not_ge hj : n < entry (R+1)).trans_le
  have hh' : (R+1)^147 ≤ 2*R^147 := by
    simpa using Delta.discount (p:=R+1) (h:=1) (d:=147) (by omega) (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma slope_log (hn : 1 < n) (hu : n < 2^(256*R^147)) :
    (n:ℝ)^((log n)^(1/147:ℝ)/512) ≤ (2:ℝ)^(R^148) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := Real.log_pos hn'
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh : log n ≤ 256*(R:ℝ)^147*log 2 := by
    have hu' : (n:ℝ) < 2^(256*R^147) := by exact_mod_cast hu
    have hx := Real.log_lt_log (by linarith) hu'
    rw [Real.log_pow] at hx
    push_cast at hx
    exact hx.le
  have hx : (log n)^(1/147:ℝ) ≤ 2*(R:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=147) (by decide) (by positivity)
    rw [one_div,show (147:ℝ) = ((147:ℕ):ℝ) by norm_num,
      Real.rpow_inv_natCast_pow hp.le (by decide),mul_pow]
    exact (hh.trans (mul_le_of_le_one_right (by positivity) he)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_pow]
  push_cast
  calc
    _ ≤ (2*(R:ℝ)/512)*(256*(R:ℝ)^147*log 2) := by gcongr
    _ = _ := by ring

/-- For every sufficiently large cap 2g, one set works at every
sufficiently large prefix with a deficit exp(-(log g)^(148/147)/512). -/
theorem logarithmic (hn : entry 294 ≤ n) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*n) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(n:ℝ)^((log n)^(1/147:ℝ)/512)) ≤
        ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨R,hR,hL,hU⟩ := tune le_rfl hn
  have he : 32 ≤ R := by omega
  have hp : 1 < n :=
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show 128*R^147 ≠ 0 by positivity)).trans_le hL
  apply power_growth ((scheme_cap he).trans hL)
  refine lt_of_le_of_lt ?_ (forest_rate he)
  rw [sub_le_sub_iff_left]
  exact one_div_le_one_div_of_le (by positivity) (slope_log hp hU)

theorem improved :
    ∀ᶠ g : ℕ in atTop, ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(g:ℝ)^((log g)^(1/147:ℝ)/512)) ≤
        ((Erdos749.box A N).card : ℝ) :=
  (eventually_ge_atTop _).mono fun _ h => logarithmic h

end Erdos749.Cedar
