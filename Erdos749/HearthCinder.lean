import Erdos749.HearthSlim

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
variable {α : ℝ}

lemma Growth.trim (h : Growth S α)
    (hs : ∀ᶠ n in atTop, (box A n).card ≤ 2*(box S (4*n)).card) :
    Growth A α := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨T,ht⟩ := eventually_atTop.mp h
  refine ⟨2*c*4^α,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop T] with n hn h₁
  have hw := ht (4*n) (by omega)
  push_cast at hw
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hw
  have hu : ((box A n).card : ℝ) ≤ 2 * (box S (4*n)).card := by exact_mod_cast hn
  linarith

lemma Growth.faint (h : Growth A α) (ha : α < 1/2) :
    Tendsto ((A+A).partialDensity Set.univ) atTop (𝓝 0) := by
  obtain ⟨c,hc,hh⟩ := h
  have ht : Tendsto (fun n : ℕ => c^2 * (n:ℝ)^(-(1-α*2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < 1-α*2 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (c^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => by
      rw [partial_eq]; exact div_nonneg (preCount_nn _ _) (by positivity)
  · filter_upwards [hh,eventually_gt_atTop 0] with n hn hp
    have hu : 0 < (n : ℝ) := by positivity
    rw [partial_eq,show -(1-α*2)=α*(↑(2:ℕ):ℝ)-1 by push_cast; ring,Real.rpow_sub hu,
      Real.rpow_mul_natCast hu.le,Real.rpow_one,← mul_div_assoc,← mul_pow]
    exact div_le_div_of_nonneg_right ((sumset_upper A n).trans
      (pow_le_pow_left₀ (preCount_nn _ _) hn 2)) hu.le

theorem cover (h : Growth S α) (ha : 0 ≤ α) (hd : α*(2*d+1) < d) :
    ∃ A : Set ℕ, S ⊆ A+A ∧ (∀ᶠ u in atTop, sumRep A u ≤ 2*d) ∧
      (∀ᶠ n in atTop, (box A n).card ≤ 2*(box S (4*n)).card) ∧
      Growth A α ∧ Tendsto ((A+A).partialDensity Set.univ) atTop (𝓝 0) := by
  obtain ⟨Y,hy,hc,hw⟩ := (lists h ha hd (by decide : 1 ≤ 4) (lists_core S)).2
  obtain ⟨A,hA,hs,hh⟩ := slim hy hw
  have hα : α < 1/2 := by nlinarith
  exact ⟨A,hs,hc.mono fun u hu => (cap_sub hA u).trans hu,hh,h.trim hh,(h.trim hh).faint hα⟩

/-- All fixed powers strictly below the square-root scale allow
a capped false positive even if every sampled target must be hit. -/
theorem subroot (h : Growth S α) (ha : 0 ≤ α) (hb : α < 1/2) :
    ∃ (A : Set ℕ) (C : ℕ), S ⊆ A+A ∧ (∀ u, sumRep A u ≤ C) ∧ Growth A α ∧
      Tendsto ((A+A).partialDensity Set.univ) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := fit hb
  obtain ⟨A,hs,hc,_,hg,he⟩ := cover h ha hd
  have hh : FiniteTest.bounded A := by
    apply Asymptotics.IsBigO.of_bound ((2*d : ℕ):ℝ)
    filter_upwards [hc] with u hu
    simpa [Real.norm_eq_abs] using (Nat.cast_le (α:=ℝ)).mpr hu
  obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hh
  exact ⟨A,C,hs,hC,hg,he⟩

end Erdos749.Hearth
