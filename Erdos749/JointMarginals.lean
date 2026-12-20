import Erdos749.JointUniversal

open Finset Real AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Joint

/-! Probability and separation formulations of the joint theorem. -/

variable {d s N r : ℕ} {T : Finset ℕ} {f : Finset ℕ → ℝ} {w : Finset ℕ → ℝ}

lemma vanishes (hw : w ∈ Set.Icc (lo d s r T) (hi d s r T)) {F : Finset ℕ}
    (h : ¬valid d s r T F) : w F = 0 := by
  have hh := hw.1 F
  have he := hw.2 F
  simp only [lo,hi,ite_eq_right h] at hh he
  exact le_antisymm he hh

lemma preserve (d r : ℕ) (ht : T ⊆ range N) (hs : T.card ≤ 2^s)
    (hc : ∀ n ∈ T, Cube n d f) (hf : ∀ F ⊆ range N, valid d s r T F → 0 ≤ f F) :
    0 ≤ (draw d s r).E (range N) f := by
  obtain ⟨w,hw,hm⟩ := universal d r ht hs
  rw [← hm f hc]
  apply sum_nonneg
  intro F hF
  apply mul_nonneg ((draw d s r).wt_pos _ _)
  by_cases hh : valid d s r T F
  · exact mul_nonneg ((lo_nonneg _ _ _ _ _).trans (hw.1 F)) (hf F (mem_powerset.mp hF) hh)
  · simp only [vanishes hw hh,zero_mul,le_refl]

/-- Every window has a law on sets satisfying all its caps and all
its targets at once. All such laws have the SAME inclusion marginals.
The probability at each jointly valid set changes by at most 2^(-r)
relatively to the original product law. -/
theorem joint_marginals (d r : ℕ) (ht : T ⊆ range N) (hs : T.card ≤ 2^s) :
    ∃ prob : Finset ℕ → ℝ,
      (∀ F, 0 ≤ prob F) ∧ (∑ F ∈ (range N).powerset, prob F) = 1 ∧
      (∀ F, ¬valid d s r T F → prob F = 0) ∧
      (∀ F, valid d s r T F → |prob F - (draw d s r).wt (range N) F| ≤
        (1/2^r) * (draw d s r).wt (range N) F) ∧
      ∀ D ⊆ range N, D.card ≤ d →
        ∑ F ∈ (range N).powerset, (if D ⊆ F then prob F else 0) =
          ∏ i ∈ D, (draw d s r).p i := by
  obtain ⟨w,hw,hm⟩ := universal d r ht hs
  let b := draw d s r
  let prob := fun F => b.wt (range N) F * w F
  refine ⟨prob,fun F => mul_nonneg (b.wt_pos _ _) ((lo_nonneg _ _ _ _ _).trans (hw.1 F)),
    ?_,?_,?_,?_⟩
  · have hh := hm (fun _ => 1) (fun n _ =>
      localScore.cube ⟨∅,by simp,fun _ _ _ => rfl⟩ n)
    rw [Coin.const] at hh
    simpa only [mul_one,Coin.E] using hh
  · intro F h
    unfold prob
    rw [vanishes hw h,mul_zero]
  · intro F h
    have hl := hw.1 F
    have hu := hw.2 F
    simp only [lo,hi,ite_eq_left h] at hl hu
    change |b.wt _ _ * w F - b.wt _ _| ≤ _ * b.wt _ _
    have hb := b.wt_pos (range N) F
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hb,mul_le_mul_of_nonneg_left hu hb]
  · intro D hD hd
    let x : Small d N := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hD,hd⟩⟩
    have hh := hm (fun F => feature d N F x) (fun n _ => (feature_local d N x).cube n)
    apply Eq.trans _ ((Eq.trans hh) (b.on_prob hD))
    exact sum_congr rfl fun F _ => by simp [feature,prob,b,x,mul_ite]

/-- Even joint nonnegative tests on arbitrarily overlapping target
windows cannot have strictly negative aggregate on every set. -/
theorem no_separation {ι : Type} (I : Finset ι) (T : ι → Finset ℕ)
    (f : ι → Finset ℕ → ℝ) (ht : ∀ i ∈ I, T i ⊆ range N)
    (hs : ∀ i ∈ I, (T i).card ≤ 2^s)
    (hc : ∀ i ∈ I, ∀ n ∈ T i, Cube n d (f i))
    (hf : ∀ i ∈ I, ∀ F ⊆ range N, valid d s r (T i) F → 0 ≤ f i F) :
    ∃ F ⊆ range N, 0 ≤ ∑ i ∈ I, f i F := by
  obtain ⟨F,hF,h⟩ := (draw d s r).maximizer (range N) (fun F => ∑ i ∈ I, f i F)
  rw [Coin.sum] at h
  exact ⟨F,hF,le_trans (sum_nonneg fun i hi => preserve d r (ht i hi) (hs i hi)
    (hc i hi) (hf i hi)) h⟩

end Erdos749.Moment.Joint
