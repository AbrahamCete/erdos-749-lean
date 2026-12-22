import Erdos749.JuniperGoods

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Supplies of moduli and factors. The crude single-scale
Chebyshev estimate is sufficient, with no prime-gap input. -/

open Real

lemma pace (j : ℕ) :
    ∀ᶠ r : ℕ in atTop, 7*((j:ℝ)+1)*log r < (r:ℝ)*log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (show (0:ℝ) < log 2 / (8*((j:ℝ)+1)) by positivity)
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually he
  filter_upwards [hh,eventually_ge_atTop 2] with r hr hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg (Real.log_natCast_nonneg r),
    abs_of_nonneg (Nat.cast_nonneg _)] at hr
  have hw := (le_div_iff₀ (by positivity : 0 < 8*((j:ℝ)+1))).mp
    (hr.trans_eq (div_mul_eq_mul_div ..))
  have hl : 0 < log r := Real.log_pos (by exact_mod_cast (show 1<r by omega))
  nlinarith [mul_pos (by positivity : 0 < (j:ℝ)+1) hl]

lemma plenty (j : ℕ) :
    ∀ᶠ r : ℕ in atTop, 4*r^j ≤ (r^(j+1)).primeCounting := by
  filter_upwards [pace j,eventually_ge_atTop 2] with r hr hs
  let n := r^(j+1)
  have hn : 2 ≤ n := hs.trans (Nat.le_self_pow (by omega) _)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : log ((n:ℝ)+1) ≤ 2*log n := by
    have hu := Real.log_le_log (by linarith : 0 < (n:ℝ)+1)
      (by nlinarith : (n:ℝ)+1 ≤ (n:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at hu
  have he := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have hw : (n:ℝ)*log 2 ≤ ((n.primeCounting:ℝ)+2)*log n := by linarith
  have hx : log n = ((j:ℝ)+1)*log r := by
    rw [show (n:ℝ)=(r:ℝ)^(j+1) by simp [n],Real.log_pow];push_cast;rfl
  have hh : 7*(r:ℝ)^j*log n < (n:ℝ)*log 2 := by
    rw [hx,show (n:ℝ)=(r:ℝ)^(j+1) by simp [n],pow_succ]
    convert mul_lt_mul_of_pos_left hr (show 0 < (r:ℝ)^j by positivity) using 1 <;> ring
  have hu := lt_of_mul_lt_mul_right (hh.trans_le hw) (Real.log_natCast_nonneg n)
  have hi : 7*r^j < n.primeCounting+2 := by exact_mod_cast hu
  have : 1 ≤ r^j := Nat.one_le_pow _ _ (by omega)
  change 4*r^j ≤ n.primeCounting
  omega

lemma batch (j : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ T : Finset ℕ, T.card = 2*r^j ∧
      ∀ p ∈ T, p.Prime ∧ r^j < p ∧ p ≤ r^(j+1) := by
  filter_upwards [plenty j,eventually_ge_atTop 2] with r hr hs
  let P := (r^(j+1)).primesLE
  let U := P \ range (r^j+1)
  have hu : 2*r^j ≤ U.card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_range,show P.card=(r^(j+1)).primeCounting from Nat.primesLE_card_eq_primeCounting _]
    have : 1 ≤ r^j := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨T,ht⟩ := powersetCard_nonempty.mpr hu
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
  refine ⟨T,hc,fun p hp => ?_⟩
  obtain ⟨hh,hp'⟩ := mem_sdiff.mp (ht hp)
  obtain ⟨hx,hp''⟩ := Nat.mem_primesLE.mp hh
  exact ⟨hp'',lt_of_not_ge (fun h => hp' (mem_range.mpr (Nat.lt_succ_of_le h))),hx⟩

end Erdos749.Juniper
