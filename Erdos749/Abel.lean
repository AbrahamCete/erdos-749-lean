import Erdos749.AbelWindow

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology
noncomputable section
namespace Erdos749.Abel

/-!
Consequences in exactly the geometric weighting used for the Abel
density of holes. Every long log-scale arc contains a witness.
-/

def ArcLaw (S T : Set ℕ) (u p : ℝ) :=
  ∃ D : ℝ, ∀ {K N : ℕ}, K ≤ N → D < Angular.width K N →
    ∃ q ∈ arc K N, 1-p + u * value T q < value Sᶜ q

theorem law {S T : Set ℕ} {u p b B : ℝ} (hu : 0 ≤ u) (hp : b < p)
    (hw : ∀ K N : ℕ, K ≤ N → window S K N + u * window T K N ≤
      b * Angular.width K N + B) : ArcLaw S T u p := by
  refine ⟨(B + 3 + u*3)/(p-b),?_⟩
  intro K N hk hd
  by_contra! h
  have hh (q : ℝ) (hq : q ∈ arc K N) :
      p * (1-q)⁻¹ ≤ majorant S K N q + u * majorant T K N q := by
    have he := add_complement S (arc_mem hq)
    have hl : p ≤ value S q + u * value T q := by linarith only [he,h q hq]
    have hn : 0 ≤ (1-q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (arc_mem hq).2.le)
    linarith only [mul_le_mul_of_nonneg_right hl hn,majorant_bound S hk hq,
      mul_le_mul_of_nonneg_left (majorant_bound T hk hq) hu]
  have h₁ := (majorant_cont S K N).intervalIntegrable (μ := volume) (mark K) (mark N)
  have h₂ := ((majorant_cont T K N).intervalIntegrable (μ := volume)
    (mark K) (mark N)).const_mul u
  have hi := intervalIntegral.integral_mono_on (mark_mono hk)
    ((log_int_arc K N).const_mul p) (h₁.add h₂) hh
  rw [intervalIntegral.integral_const_mul,log_arc,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul] at hi
  linarith only [hi,majorant_integral S K N,mul_le_mul_of_nonneg_left (majorant_integral T K N) hu,
    hw K N hk,(div_lt_iff₀ (sub_pos.mpr hp)).mp hd]

lemma upper_ge {S T : Set ℕ} {u p : ℝ} (hu : 0 ≤ u) (h : ArcLaw S T u p) :
    1-p ≤ upper Sᶜ := by
  have hb : ∀ᶠ q in 𝓝[<] (1:ℝ), value Sᶜ q ≤ 1 := by
    filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with q hq
    linarith only [value_nn S hq,add_complement S hq]
  refine le_limsup_of_frequently_le (frequently_iff.mpr ?_)
    (isBoundedUnder_of_eventually_le hb)
  intro U hU
  obtain ⟨l,hl,hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hU
  have ht : Tendsto cut atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K,hK⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr (show l < 1 from hl)))).exists
  obtain ⟨D,hD⟩ := h
  obtain ⟨N,hN,hw⟩ := ((eventually_ge_atTop K).and
    (log_tendsto.eventually_gt_atTop (D+log (pt K)))).exists
  obtain ⟨q,hq,hv⟩ := hD hN (by unfold Angular.width; linarith)
  have hm : l < mark K := lt_sub_comm.mpr hK
  refine ⟨q,hsub ⟨hm.le.trans hq.1,(arc_mem hq).2⟩,?_⟩
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hu (value_nn T (arc_mem hq)))) hv.le

theorem arc_five {A : Set ℕ} (ha : ∀ᶠ n in atTop, sumRep A n ≤ 5)
    {p : ℝ} (hp : Angular.fiveBound < p) : ArcLaw (A+A) ∅ 0 p := by
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  obtain ⟨B,hB⟩ := five_windows ha hb
  exact law (B := B) le_rfl hb' (fun K N hk => by simpa [Angular.width] using hB K N hk)

theorem arc_seven {A : Set ℕ} (ha : ∀ᶠ n in atTop, sumRep A n ≤ 7)
    {p : ℝ} (hp : Angular.sevenBound < p) : ArcLaw (A+A) (level A 4) (1/3) p := by
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  obtain ⟨B,hB⟩ := seven_windows ha hb
  exact law (B := B) (by norm_num) hb' (fun K N hk => by
    rw [one_div_mul_eq_div]
    exact hB K N hk)

theorem five {A : Set ℕ} (ha : ∀ᶠ n in atTop, sumRep A n ≤ 5) :
    1 - Angular.fiveBound ≤ upper (A+A)ᶜ := by
  by_contra! h
  obtain ⟨p,hp,hp'⟩ := exists_between (show Angular.fiveBound < 1 - upper (A+A)ᶜ by linarith)
  linarith only [hp',upper_ge le_rfl (arc_five ha hp)]

theorem seven {A : Set ℕ} (ha : ∀ᶠ n in atTop, sumRep A n ≤ 7) :
    1 - Angular.sevenBound ≤ upper (A+A)ᶜ := by
  by_contra! h
  obtain ⟨p,hp,hp'⟩ := exists_between (show Angular.sevenBound < 1 - upper (A+A)ᶜ by linarith)
  linarith only [hp',upper_ge (by norm_num) (arc_seven ha hp)]

end Erdos749.Abel
