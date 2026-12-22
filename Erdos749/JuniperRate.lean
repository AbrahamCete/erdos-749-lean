import Erdos749.JuniperPlan

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Arbitrary caps, not just selected parameters. No constants
inside the exponential are needed below the endpoint. -/

open Real

variable {α β : ℝ}

lemma Attain.down (h : Attain g β) (ha : α ≤ β) : Attain g α := by
  obtain ⟨A,hi,hb,hh⟩ := h
  refine ⟨A,hi,hb,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with N hn he
  apply le_trans _ hn
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast he)
    (sub_le_sub_left (one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_le_exp.mpr ha)) _)

lemma adjust (hj : 0 < j) (hm : 2*j ≤ m) (hg : 2^(128*m^j) ≤ g) :
    ∃ r ≥ m, 2^(128*r^j) ≤ g ∧ g < 2^(256*r^j) := by
  let F (i : ℕ) := 2^(128*i^j) ≤ g
  let r := Nat.findGreatest F (g+1)
  have excess (i : ℕ) (hh : F i) : i < g := by
    have hu := Nat.lt_two_pow_self (n:=128*i^j)
    have he : i ≤ i^j := Nat.le_self_pow hj.ne' _
    unfold F at hh
    omega
  have hh : m ≤ g+1 := by have := excess m hg;omega
  have hr : F r := Nat.findGreatest_spec (P:=F) hh hg
  have hR : m ≤ r := Nat.le_findGreatest (P:=F) hh hg
  refine ⟨r,hR,hr,?_⟩
  have hx : ¬ F (r+1) := Nat.findGreatest_is_greatest (P:=F) (n:=g+1)
    (Nat.lt_succ_self r) (by have := excess r hr;omega)
  apply (lt_of_not_ge hx : g < 2^(128*(r+1)^j)).trans_le
  have hh' : (r+1)^j ≤ 2*r^j := by
    simpa using Delta.discount (p:=r+1) (h:=1) (d:=j) (by omega) (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma fit_log (hg : 0 < g) (hu : g < 2^(256*r^j)) :
    log g ≤ 256*(r:ℝ)^j := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hv : log 2 ≤ 1 := by linarith
  have hh := Real.log_lt_log (by positivity : 0 < (g:ℝ))
    (by exact_mod_cast hu : (g:ℝ) < 2^(256*r^j))
  rw [Real.log_pow] at hh
  push_cast at hh
  exact hh.le.trans (mul_le_of_le_one_right (by positivity) hv)

lemma slack (ha : (j:ℝ)*α < k) :
    ∀ᶠ r : ℕ in atTop, (256*(r:ℝ)^j)^α ≤ (r:ℝ)^k * log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((256:ℝ)^α/log 2)),
    eventually_ge_atTop 1] with r hr h1
  have h0 : 0 < (r:ℝ) := by exact_mod_cast h1
  change (256:ℝ)^α/log 2 ≤ (r:ℝ)^((k:ℝ)-j*α) at hr
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul h0.le]
  apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hr) (by positivity :
    0 ≤ (r:ℝ)^((j:ℝ)*α))).trans_eq
  rw [mul_right_comm,←Real.rpow_add h0,sub_add_cancel,Real.rpow_natCast]

theorem Bridge.all (h : Bridge j k) (hj : 0 < j) (h0 : 0 ≤ α) (ha : (j:ℝ)*α < k) :
    ∀ᶠ g : ℕ in atTop, Attain g ((log g)^α) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((h.and (slack ha)).and (eventually_ge_atTop (2*j)))
  filter_upwards [eventually_ge_atTop (2^(128*m^j))] with g hg
  obtain ⟨r,hr,hl,hu⟩ := adjust hj (hm m le_rfl).2 hg
  have hh := hm r hr
  have hp : 0 < g := (by positivity : 0 < 2^(128*m^j)).trans_le hg
  exact (hh.1.1 g hl).down
    ((Real.rpow_le_rpow (Real.log_natCast_nonneg _) (fit_log hp hu) h0).trans hh.1.2)

/-- An all-prefix, fixed-cap exponent with any logarithmic power
strictly below 6/5 in the exponent of the deficit. -/
theorem improved (h0 : 0 ≤ α) (ha : α < 6/5) :
    ∀ᶠ g : ℕ in atTop, ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-exp (-(log g)^α)) ≤
        ((Erdos749.box A N).card : ℝ) := by
  have hp : 0 < 6 - 5*α := by linarith
  obtain ⟨u,hu⟩ := exists_nat_gt ((44*α-44)/(6-5*α))
  let d := u+11
  have hd : 11 ≤ d := by omega
  have hh : ((5*d+44:ℕ):ℝ)*α < ((6*d+44:ℕ):ℝ) := by
    have he := (div_lt_iff₀ hp).mp hu
    unfold d
    push_cast
    linarith
  simpa only [Attain,Real.exp_neg,one_div] using
    (transfer hd).all (by omega) h0 hh

end Erdos749.Juniper
