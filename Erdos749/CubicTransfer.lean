import Erdos749.CubicScores
import Erdos749.TiltInterior

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! Interior Poisson moment laws transfer to exact finite one-fibre laws. -/

def row (t : ℕ) (u : ℝ) (i : ℕ) : Fin t → ℝ :=
  ((i:ℝ)+1) • sample t i - u • sample t (i+1)

def bias (t : ℕ) (u : ℝ) (n : ℕ) : Fin t → ℝ :=
  fun k => moment (profile u) (k.val+1) n-u*moment (profile u) k.val n

lemma bias_limit (t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (bias t u) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro k
  have he := (factorial_limit hu (k.val+1)).sub ((factorial_limit hu k.val).const_mul u)
  rw [pow_succ',sub_self] at he
  exact he

lemma row_inj {t : ℕ} (ht : 0 < t) (u : ℝ) : Function.Injective (row t u) := by
  intro i j h
  have he := congrFun h ⟨0,ht⟩
  simp [row,sample,fall] at he
  exact he

lemma transfer {t g n : ℕ} {u : ℝ} (ht : 0 < t)
    (h : bias t u n ∈ convexHull ℝ (↑((range g).image (row t u)) : Set (Fin t → ℝ))) :
    Matches (profile u) t g n := by
  obtain ⟨q,hq,hs,hc⟩ := Finset.mem_convexHull.mp h
  have hi := (row_inj ht u).injOn (s := (range g : Set ℕ))
  rw [centerMass_eq_of_sum_1 _ _ hs,sum_image hi] at hc
  rw [sum_image hi] at hs
  refine ⟨(range g).image Nat.succ,fun i => q (row t u (i-1)),?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨Nat.succ_pos _,mem_range.mp hi,hq _ (mem_image_of_mem _ hi)⟩
  intro j hj
  rw [sum_image Nat.succ_injective.injOn]
  simp only [Nat.succ_sub_one]
  induction j with
  | zero => simpa [fall,moment_zero] using hs
  | succ j ih =>
    have he := congrFun hc (⟨j,hj⟩ : Fin t)
    rw [Finset.sum_apply] at he
    simp only [id_eq, Pi.smul_apply, row, Pi.sub_apply, sample, smul_eq_mul,
      bias, mul_sub, sum_sub_distrib] at he
    have hh := ih (by omega)
    simp only [fall_step]
    rw [← hh,Finset.mul_sum] at he
    have hr : ∑ i ∈ range g, q (row t u i)*(u*fall j (i+1)) =
        ∑ i ∈ range g, u*(q (row t u i)*fall j (i+1)) :=
      sum_congr rfl fun _ _ => by ring
    unfold row at hr ⊢
    rw [hr] at he
    exact sub_left_injective he

lemma interior_transfer {t g : ℕ} {u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (h : convexHull ℝ (↑((range g).image (row t u)) : Set (Fin t → ℝ)) ∈
      𝓝 (0 : Fin t → ℝ)) : Possible t g := by
  refine ⟨profile u,?_,((bias_limit t hu).eventually h).mono (fun _ hn => transfer ht hn)⟩
  refine squeeze_zero (profile u).pos (fun i => min_le_right 1 (√(2*u)*central i)) ?_
  simpa only [mul_zero] using central_zero.const_mul (√(2*u))

theorem all_orders {t : ℕ} (ht : 0 < t) : Possible t (30*t) :=
  interior_transfer (u := rate t) ht (by unfold rate; positivity) (interior_hull ht)

end Erdos749.Moment.Cubic
