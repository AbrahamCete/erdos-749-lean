import Erdos749.ExposureThin

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The integer support 1,...,k+1 is affinely independent in the
coordinates (x)₁,...,(x)ₖ. Interiority is relative to the hyperplane
of fixed mass at zero. -/

variable {k g : ℕ} {u z : ℝ} {w : ℕ → ℝ}

def cloud (t : Fin k → ℝ) (i : ℕ) : Fin k → ℝ :=
  fun j => fall (j.val+1) (i+1) - t j

lemma cloud_inj (hk : 0 < k) (t : Fin k → ℝ) : Function.Injective (cloud t) := by
  intro i j h
  have he := congrFun h ⟨0,hk⟩
  simpa [cloud,fall] using he

lemma back (f : ℕ → ℝ) (j : ℕ) (h : ∀ i < j, f (i+1) = 0) : diff j f 0 = f 0 := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [diff_after,ih,h 0 (by omega),sub_zero]
    intro i hi
    rw [h _ (by omega),h _ (by omega),sub_self]

lemma cloud_total (t : Fin k → ℝ) (L : (Fin k → ℝ) →L[ℝ] ℝ)
    (h : ∀ i ≤ k, L (cloud t i) = 0) : L = 0 := by
  let W : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j => x j.succ - x 0 * t j
      map_add' := by intro x y; ext j; simp; ring
      map_smul' := by intro a x; ext j; simp; ring }
  let P := L.comp (LinearMap.toContinuousLinearMap W)
  have he (i) (hi : i < k+1) : P (sample (k+1) (i+1)) = 0 := by
    change L (fun j => fall (j.val+1) (i+1) - fall 0 (i+1) * t j) = 0
    simp only [show fall 0 (i+1) = 1 by simp [fall],one_mul]
    exact h i (by omega)
  have hz : P = 0 := by
    apply sample_total
    intro i hi
    cases i with
    | zero => exact (back _ _ he).symm.trans (vanishing P _)
    | succ i => exact he _ (by omega)
  ext x
  have hh := DFunLike.congr_fun hz (Fin.cons (α := fun _ => ℝ) 0 x)
  change L (fun j : Fin k => (Fin.cons (α := fun _ => ℝ) 0 x) j.succ -
    (Fin.cons (α := fun _ => ℝ) 0 x) 0 * t j) = 0 at hh
  simpa using hh

def target (k : ℕ) (z : ℝ) (f : ℕ → ℝ) : Fin k → ℝ := fun i => f (i.val+1)/(1-z)

def middleRow (k : ℕ) (u z : ℝ) := target k z (fun j => u^j)

def basin (k g : ℕ) (u z : ℝ) :=
  convexHull ℝ (↑((range g).image (cloud (middleRow k u z))) : Set (Fin k → ℝ))

lemma Spread.centered (h : Spread k g u z w) :
    ∑ i ∈ range g, w i • cloud (middleRow k u z) i = 0 := by
  ext j
  have hp := sub_pos.mpr h.room
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,cloud,middleRow,target,smul_eq_mul,mul_sub,sum_sub_distrib,
    ← Finset.sum_mul,h.moment _ j.isLt,h.mass,Pi.zero_apply,mul_div_cancel₀ _ hp.ne',sub_self]

lemma Spread.interior (h : Spread k g u z w) : basin k g u z ∈ 𝓝 (0 : Fin k → ℝ) := by
  apply full_hull
  · exact (nonempty_range_iff.mpr (ne_of_gt (Nat.zero_le _ |>.trans_lt h.fits))).image _
  intro L hl
  by_contra! hh
  let t := middleRow k u z
  have hp (i) (hi : i ∈ range g) : 0 ≤ w i * L (cloud t i) :=
    mul_nonneg (h.nonneg _ hi) (hh _ (mem_image_of_mem _ hi))
  have hs : ∑ i ∈ range g, w i * L (cloud t i) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg L h.centered
  apply hl
  apply cloud_total t
  intro i hi
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hp).mp hs i
    (mem_range.mpr (hi.trans_lt h.fits)))).resolve_left (h.pos _ hi).ne'

lemma Spread.stable (hk : 0 < k) (hu : 0 < u) (h : Spread k g u z w) :
    ∃ a : ℝ, 0 < a ∧ Stable k g u a z := by
  let t := middleRow k u z
  have hp := sub_pos.mpr h.room
  have ht : Tendsto (fun x => target k z (model x)) (𝓝 (point u)) (𝓝 t) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have he := (model_cont hu (j.val+1)).tendsto.div_const (1-z)
    rw [model_point hu] at he
    exact he
  refine locally_stable hu (fun f => target k z f - t ∈ basin k g u z) ?_ ?_
  · have hh := ht.sub_const t
    rw [sub_self] at hh
    exact hh.eventually h.interior
  intro m l r hl hr hm hb
  obtain ⟨q,hq,hs,hc⟩ := Finset.mem_convexHull.mp hb
  have hi := (cloud_inj hk t).injOn (s := (range g : Set ℕ))
  rw [centerMass_eq_of_sum_1 _ _ hs,sum_image hi] at hc
  rw [sum_image hi] at hs
  refine ⟨fun i => (1-z)*q (cloud t i),h.zero,hl,hr,hm,
    fun _ hj => mul_nonneg hp.le (hq _ (mem_image_of_mem _ (mem_range.mpr hj))),?_⟩
  intro j hj
  cases j with
  | zero =>
    simp only [show ∀ n, fall 0 n = 1 by simp [fall],mul_one,← Finset.mul_sum,hs]
    simp [hyper,fall]
  | succ j =>
    have he := congrFun hc (⟨j,hj⟩ : Fin k)
    rw [Finset.sum_apply] at he
    change (∑ i ∈ range g, q (cloud t i)*(fall (j+1) (i+1)-t ⟨j,hj⟩)) =
      hyper m l r (j+1)/(1-z)-t ⟨j,hj⟩ at he
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_left_inj] at he
    simp only [show fall (j+1) 0 = 0 by simp [fall,Nat.descFactorial],mul_zero,add_zero,
      mul_assoc,← Finset.mul_sum,he,mul_div_cancel₀ _ hp.ne']

end Erdos749.Moment.Exposure
