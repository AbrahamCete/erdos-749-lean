import Erdos749.ExposureVertex
import Erdos749.ExposureDelay
import Erdos749.ExposureParameters

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Lift an interior scalar Poisson law through order k to exact
independent vertex inclusion marginals through order 2k+1. -/

variable {k g : ℕ} {u : ℝ}

/-- The product profile does not depend on either target or horizon. -/
theorem soft_lift {Z : ℝ} (hu : 0 < u) (ho : ∃ a : ℝ, 0 < a ∧ Stable k g u a Z) :
    ∃ a : Coin, Tendsto a.p atTop (𝓝 0) ∧ Soft Z a (2*k+1) (2*g+1) := by
  obtain ⟨z⟩ := parameters hu ho
  have hp := z.p0
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((Marked.vanishes u).eventually_le_const
    (by positivity : 0 < z.p/2))
  let a := delay u J
  have hx (i) : 0 ≤ a.p i ∧ a.p i ≤ z.p/2 := by
    refine ⟨a.pos i,?_⟩
    by_cases h : i < J
    · simpa only [a,delay,ite_eq_left h] using (show (0:ℝ) ≤ z.p/2 by positivity)
    · simpa only [a,delay,ite_eq_right h] using hJ i (le_of_not_gt h)
  have he := z.a0
  refine ⟨a,delay_zero u J,?_⟩
  have ht := (delay_total hu.le J).eventually
    (Metric.ball_mem_nhds u (by positivity : 0 < z.a/4))
  filter_upwards [ht] with n hn
  intro N hN
  have hb : Blend a.p (fun i => a.p (n-i)) z.p := ⟨z.p0,z.p1,hx,fun _ => hx _⟩
  obtain ⟨v,hv⟩ := z.draw (slots n) hb (by rw [← Real.dist_eq]; exact hn)
  exact read_vertex hN hv

theorem lift (o : OpenLaw k g u) : Possible (2*k+1) (2*g+1) := by
  obtain ⟨a,ha,hh⟩ := soft_lift o.pos o.stable
  exact ⟨a,ha,hh.hard⟩

lemma three_straddle {L : (Fin 3 → ℝ) →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ n < 5, L (Cubic.row 3 (9/4) n) < 0 := by
  by_contra! h
  let B := Pi.basisFun ℝ (Fin 3)
  have expand (x : Fin 3 → ℝ) : ∑ i, x i * L (B i) = L x := by
    simpa [B,map_sum,Pi.basisFun_repr,smul_eq_mul] using congrArg L (B.sum_repr x)
  have hh (n : ℕ) (hn : n < 5) : 0 ≤ ∑ i, Cubic.row 3 (9/4) n i * L (B i) := by
    rw [expand]; exact h n hn
  have a := hh 0 (by decide)
  have b := hh 1 (by decide)
  have c := hh 2 (by decide)
  have e := hh 3 (by decide)
  have f := hh 4 (by decide)
  norm_num [Fin.sum_univ_succ,Cubic.row,sample,fall,Nat.descFactorial] at a b c e f
  have hz (i : Fin 3) : L (B i) = 0 := by
    fin_cases i <;> norm_num <;> linarith only [a,b,c,e,f]
  apply hL
  ext x
  simpa [hz] using (expand x).symm

lemma room_three : OpenLaw 3 5 (9/4) := by
  refine ⟨by decide,by norm_num,?_⟩
  apply full_hull
  · exact (nonempty_range_iff.mpr (by decide : 5 ≠ 0)).image _
  · intro L hl
    obtain ⟨i,hi,he⟩ := three_straddle hl
    exact ⟨_,mem_image_of_mem _ (mem_range.mpr hi),he⟩

lemma room_five : OpenLaw 5 8 (10/3) := by
  refine ⟨by decide,by norm_num,?_⟩
  apply full_hull
  · exact (nonempty_range_iff.mpr (by decide : 8 ≠ 0)).image _
  · intro L hl
    obtain ⟨i,hi,he⟩ := Cubic.five_straddle hl
    exact ⟨_,mem_image_of_mem _ (mem_range.mpr hi),he⟩

theorem seven : Possible 7 11 := lift room_three
theorem eleven : Possible 11 17 := lift room_five

theorem all_orders (hk : 0 < k) : Possible (2*k+1) (60*k+1) := by
  have hh : OpenLaw k (30*k) (rate k) := ⟨hk,by unfold rate; positivity,interior_hull hk⟩
  rw [show 60*k = 2*(30*k) by ring]
  exact lift hh

end Erdos749.Moment.Exposure
