import Erdos749.OctaFour
import Erdos749.OctaProfile

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! Positive marginal laws on the marked-pair space, with the
same trimmed profile at all targets. -/

open Exposure

variable {a : Coin} {n K : ℕ} {u : ℝ} {v : Draw V}

def vacant (X : V) : ℝ := if X = ∅ then 1 else 0

def Mask (a : Coin) (n : ℕ) (v : Draw V) :=
  v.On (fun H => H ⊆ slots n ∧ H.card ≤ 4) ∧
  ∀ U ⊆ slots n, v.E (Marked.test U) = Marked.entry (a.prob n) factor U

lemma initial (h : ∀ S ⊆ slots n, 0 ≤ weights u n S) :
    ∃ v, Mask (profile u) n v ∧ v.E vacant = weights u n ∅ := by
  let T := (slots n).powerset
  have hw (X) (hx : X ∈ T) := h X (mem_powerset.mp hx)
  have he : ∑ X ∈ T, weights u n X = 1 := by
    have hh := Marked.marginal (empty_subset (slots n))
      (Marked.entry ((profile u).prob n) factor)
    simpa [weights,Marked.test,Marked.entry,factor,T] using hh
  refine ⟨Draw.weighted T _ hw he,⟨?_,fun _ hh => Marked.marginal hh _⟩,?_⟩
  · intro f hf
    rw [Draw.weighted_E]
    refine sum_nonneg fun X hx => ?_
    by_cases hc : X.card ≤ 4
    · exact mul_nonneg (hw _ hx) (hf X ⟨mem_powerset.mp hx,hc⟩)
    · rw [four_top u n X (lt_of_not_ge hc),zero_mul]
  · rw [Draw.weighted_E]
    simp [vacant,T,mul_ite]

lemma trim_prob (a : Coin) (hi : i ∈ slots n) :
    (trim a K).prob n i = if i < K then 0 else a.prob n i := by
  have := (slot _ _).mp hi
  by_cases hh : i < K
  · simp [Coin.prob,trim,hh]
  · simp [Coin.prob,trim,hh,show ¬ n-i < K by omega]

lemma Mask.cut (h : Mask a n v) (K : ℕ) :
    Mask (trim a K) n (v.map (· \ range K)) := by
  refine ⟨h.1.map (fun _ hx => ⟨sdiff_subset.trans hx.1,
    (card_le_card sdiff_subset).trans hx.2⟩),?_⟩
  intro U hu
  rw [Draw.map_E]
  by_cases hh : ∃ i ∈ U, i < K
  · obtain ⟨i,hi,hl⟩ := hh
    have hx (F : V) : ¬ U ⊆ F \ range K :=
      fun h => (mem_sdiff.mp (h hi)).2 (mem_range.mpr hl)
    rw [Marked.entry,prod_eq_zero hi (by rw [trim_prob _ (hu hi),ite_eq_left hl]),mul_zero]
    simp only [Marked.test,ite_eq_right (hx _),Draw.const]
  push Not at hh
  have he (F : V) : U ⊆ F \ range K ↔ U ⊆ F :=
    ⟨fun h => h.trans sdiff_subset,fun h i hi =>
      mem_sdiff.mpr ⟨h hi,mt mem_range.mp (hh i hi).not_gt⟩⟩
  simp only [Marked.test,he]
  refine Eq.trans (h.2 _ hu) ?_
  unfold Marked.entry
  congr 1
  exact prod_congr rfl fun i hi => by rw [trim_prob _ (hu hi),ite_eq_right (hh i hi).not_gt]

lemma early (a : Coin) (hn : n < K) : Mask (trim a K) n (Draw.point ∅) := by
  refine ⟨fun f hf => hf _ ⟨empty_subset _,by simp⟩,?_⟩
  intro U hu
  change Marked.test U ∅ = _
  rcases U.eq_empty_or_nonempty with h|h
  · simp [h,Marked.test,Marked.entry,factor]
  obtain ⟨i,hi⟩ := h
  have := (slot _ _).mp (hu hi)
  rw [Marked.entry,prod_eq_zero hi (by rw [trim_prob _ (hu hi),ite_eq_left (by omega)]),mul_zero]
  simp [Marked.test,ne_empty_of_mem hi]

def lost (K : ℕ) (H : V) := ∑ i ∈ range K, Marked.test {i} H

lemma vacant_le (K : ℕ) (H : V) : vacant (H \ range K) ≤ vacant H + lost K H := by
  have ht (i) (_ : i ∈ range K) : 0 ≤ Marked.test {i} H := by
    unfold Marked.test; split <;> norm_num
  have hx : 0 ≤ lost K H := sum_nonneg ht
  by_cases he : H \ range K = ∅
  · have hs := sdiff_eq_empty_iff_subset.mp he
    rcases H.eq_empty_or_nonempty with h|h
    · rw [h] at hx ⊢
      simpa [vacant] using hx
    · obtain ⟨i,hi⟩ := h
      have hh : 1 ≤ lost K H := by
        simpa [Marked.test,hi,lost] using single_le_sum ht (hs hi)
      simp [vacant,he,ne_empty_of_mem hi,hh]
  · simp only [vacant,ite_eq_right he]; split <;> linarith

lemma Mask.loss (h : Mask a n v) (K : ℕ) :
    (v.map (· \ range K)).E vacant ≤ v.E vacant + ∑ i ∈ range K, a.prob n i := by
  rw [Draw.map_E]
  refine (h.1.mono (g := vacant + lost K) (fun H _ => vacant_le _ _)).trans ?_
  rw [map_add]
  apply add_le_add (le_refl _)
  unfold lost
  rw [Draw.sum_E]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ slots n
  · rw [h.2 _ (singleton_subset_iff.mpr hi)]
    simp [Marked.entry,factor]
  · have he : v.E (Marked.test {i}) = v.E (fun _ => 0) := by
      exact h.1.congr fun F hf => by simp [Marked.test,mt (@hf.1 i) hi]
    rw [he,v.const]
    exact a.prob_pos _ _

def Ready (a : Coin) (e : ℕ → ℝ) :=
  (∀ N, Priced a (range N)) ∧ ∀ n, ∃ v, Mask a n v ∧ v.E vacant ≤ e n

theorem ready_after (hu : 0 < u) (hh : u < 2) (J : ℕ) :
    ∃ K ≥ J, ∃ e : ℕ → ℝ,
      Ready (trim (profile u) K) e ∧ Tendsto e atTop (𝓝 (limit u 0)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (four_late hu.le hh)
  obtain ⟨K,hJ,hK,hp⟩ := ((eventually_ge_atTop J).and
    ((eventually_ge_atTop B).and (price_profile hu hh))).exists
  let a := profile u
  let e (n : ℕ) := if n < K then (1:ℝ) else weights u n ∅ + ∑ i ∈ range K, a.prob n i
  refine ⟨K,hJ,e,⟨hp,?_⟩,?_⟩
  · intro n
    by_cases hn : n < K
    · refine ⟨Draw.point ∅,early a hn,?_⟩
      change vacant ∅ ≤ _
      simp [vacant,e,hn]
    obtain ⟨v,hv,he⟩ := initial (hB n (by omega))
    refine ⟨_,hv.cut K,(hv.loss K).trans ?_⟩
    rw [he]
    simp [e,hn,a]
  · have hs : Tendsto (fun n => ∑ i ∈ range K, a.prob n i) atTop (𝓝 0) := by
      have ht (i : ℕ) (_ : i ∈ range K) :
          Tendsto (fun n => a.prob n i) atTop (𝓝 0) := by
        have hh : Tendsto (fun n => n-i) atTop atTop :=
          tendsto_atTop.2 fun b => (eventually_ge_atTop (b+i)).mono fun _ hn => by omega
        simpa [Coin.prob,a,Function.comp_def] using
          ((Marked.vanishes u).comp hh).const_mul (a.p i)
      simpa using tendsto_finsetSum _ ht
    have ht := (four_empty hu.le).add hs
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop K] with n hn
    simp [e,hn.not_gt]

theorem ready (hu : 0 < u) (hh : u < 2) :
    ∃ a : Coin, ∃ e : ℕ → ℝ, Ready a e ∧ Tendsto e atTop (𝓝 (limit u 0)) := by
  obtain ⟨K,_,e,h,he⟩ := ready_after hu hh 0
  exact ⟨_,e,h,he⟩

theorem arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Coin, ∃ e : ℕ → ℝ, ∃ z < ε, Ready a e ∧ Tendsto e atTop (𝓝 z) := by
  let t := min ε 1
  have ht : 0 < t := lt_min hε one_pos
  have h₁ : t ≤ 1 := min_le_right _ _
  have h₂ : t ≤ ε := min_le_left _ _
  have h₃ : t^4 ≤ t := pow_le_of_le_one ht.le h₁ (by decide)
  obtain ⟨a,e,ha,he⟩ := ready (u := 2-t) (by linarith) (by linarith)
  refine ⟨a,e,_,?_,ha,he⟩
  rw [limit_zero,sub_sub_cancel]
  linarith

end Erdos749.Moment.Octa
