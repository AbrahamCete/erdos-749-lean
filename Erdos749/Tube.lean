import Erdos749.Profile

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
The strict unit margin is uniform over all split positions. Thus, for
fixed H, only a finite set of pairs of shifted representations can
violate the comparison between the high and low profiles.
-/

open scoped Topology

lemma agg_at {α X : Type} [TopologicalSpace X] (l : List α) (f : α → X → ℝ) (x : X)
    (hf : ∀ a, ContinuousAt (f a) x) :
    ContinuousAt (fun t => agg l fun a => f a t) x := by
  induction l with
  | nil => exact continuousAt_const
  | cons a l ih => simp only [agg_cons]; exact (hf a).add ih

lemma grids_cont (l : List P) {X : Type} [TopologicalSpace X] (x y : X → ℝ)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => grids l (x t) (y t)) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply agg_at
  intro p
  apply Continuous.continuousAt
  exact ((val_cont p).comp (show Continuous (fun t => angle (x t)) by unfold angle; fun_prop)).mul
    ((val_cont p).comp (show Continuous (fun t => angle (y t)) by unfold angle; fun_prop))

abbrev Space := (ℝ × ℝ) × (ℝ × ℝ)

lemma form_at {X : Type} [TopologicalSpace X] (w : Row) {x y u v : X → ℝ} {a : X}
    (hx : ContinuousAt x a) (hy : ContinuousAt y a)
    (hu : ContinuousAt u a) (hv : ContinuousAt v a) :
    ContinuousAt (fun t => form w (x t) (y t) (u t) (v t)) a := by
  apply agg_at
  intro
  apply agg_at
  intro
  unfold powers
  fun_prop

lemma shape_at (w : Row) (z : Space) (hr : 0 < z.2.1) (ht : 0 < z.2.2) :
    ContinuousAt (fun p : Space => shape w p.1.1 p.1.2 p.2.1 p.2.2) z := by
  have hm : (z.2.1+z.2.2)/2 ≠ 0 := by positivity
  simp only [shape, average]
  refine ContinuousAt.div ?_ (by fun_prop) hm
  refine ContinuousAt.div ?_ continuousAt_const (by norm_num)
  refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_) ?_
  all_goals apply form_at <;> fun_prop (disch := assumption)

def flow (d : Data) (z : Space) := profile d z.1.1 z.1.2 z.2.1 z.2.2

lemma flow_at (d : Data) (z : Space) (hr : 0 < z.2.1) (ht : 0 < z.2.2) :
    ContinuousAt (flow d) z := by
  have h (l : List Row) := agg_at l (fun w (p : Space) =>
    shape w p.1.1 p.1.2 p.2.1 p.2.2) z (fun w => shape_at w z hr ht)
  have he (l : List P) := (grids_cont l (fun p : Space => p.1.1)
    (fun p => p.1.2) (by fun_prop) (by fun_prop)).continuousAt (x := z)
  have hr' : √z.2.1 * √z.2.2 ≠ 0 := by positivity
  have ht' : z.2.1 * z.2.2 ≠ 0 := by positivity
  exact ((h d.high).add ((he d.product).div (by fun_prop) hr')).sub
    (((h d.low).add continuousAt_const).add
      ((he (d.affine.map Prod.fst)).div (by fun_prop) ht'))

lemma profile_bound (d : Data) :
    ∃ δ > (0:ℝ), ∀ p q : Pair, ∀ r t : ℝ, |r-1| < δ → |t-1| < δ →
    |profile d (posn p) (posn q) r t - profile d (posn p) (posn q) 1 1| < 1 := by
  let I := Set.Icc (0:ℝ) 1
  let J := Set.Icc ((1:ℝ)/2) 2
  let U : Set Space := (I ×ˢ I) ×ˢ (J ×ˢ J)
  have hc : IsCompact U := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  have hf : ContinuousOn (flow d) U := by
    intro z hz
    exact (flow_at d z (by linarith [show 1/2 ≤ z.2.1 from hz.2.1.1])
      (by linarith [show 1/2 ≤ z.2.2 from hz.2.2.1])).continuousWithinAt
  obtain ⟨ε,he,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) 1 zero_lt_one
  refine ⟨min ε (1/2),by positivity,?_⟩
  intro p q r t hr ht
  have h1 : (1:ℝ) ∈ J := by norm_num [J]
  have hmem {s : ℝ} (hs : |s-1| < min ε (1/2)) : s ∈ J := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_min_iff.mp hs).2
    exact ⟨by linarith, by linarith⟩
  have hpq : (posn p, posn q) ∈ I ×ˢ I := ⟨posn_mem _,posn_mem _⟩
  rw [← Real.dist_eq]
  exact h ((posn p,posn q),r,t) ⟨hpq,hmem hr,hmem ht⟩
    ((posn p,posn q),1,1) ⟨hpq,h1,h1⟩
    (by simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_self, abs_zero, max_self,
      max_lt_iff] using And.intro he (And.intro (lt_min_iff.mp hr).1 (lt_min_iff.mp ht).1))

end Erdos749.Angular
