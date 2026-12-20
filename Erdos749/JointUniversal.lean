import Erdos749.JointDual

open Finset Real AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Joint

/-! The observable space can be the full intersection of the cube
classes. A product of compact intervals and geometric separation give
one common, pointwise bounded density correction for all observables. -/

variable {d s N r : ℕ} {T : Finset ℕ}

abbrev Test (d : ℕ) (T : Finset ℕ) :=
  {f : Finset ℕ → ℝ // ∀ n ∈ T, Cube n d f}

def evals (d : ℕ) (T F : Finset ℕ) : Test d T → ℝ := fun f => f.val F

def integrate (d s r N : ℕ) (T : Finset ℕ) :
    (Finset ℕ → ℝ) →ₗ[ℝ] (Test d T → ℝ) where
  toFun w := ∑ F ∈ (range N).powerset, ((draw d s r).wt (range N) F * w F) • evals d T F
  map_add' v w := by simp only [Pi.add_apply,mul_add,add_smul,sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
    exact sum_congr rfl fun F _ => by rw [mul_left_comm]

lemma continuous_int (d s r N T) : Continuous (integrate d s r N T) := by
  change Continuous (fun w : Finset ℕ → ℝ => ∑ F ∈ (range N).powerset,
    ((draw d s r).wt (range N) F * w F) • evals d T F)
  fun_prop

lemma projection (d s r N T) (L : (Test d T → ℝ) →L[ℝ] ℝ) (w : Finset ℕ → ℝ) :
    L (integrate d s r N T w) =
      (draw d s r).E (range N) (fun F => w F * L (evals d T F)) := by
  simp only [integrate,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,Coin.E,
    mul_assoc]

lemma score (d T) (L : (Test d T → ℝ) →L[ℝ] ℝ) :
    ∀ n ∈ T, Cube n d (fun F => L (evals d T F)) := by
  intro n hn F B hb hl
  have he : ∑ U ∈ B.powerset, (-1:ℝ)^U.card • evals d T (F ∪ ends n U) = 0 := by
    ext f
    rw [Finset.sum_apply]
    exact f.property n hn F B hb hl
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg L he

lemma common (d r : ℕ) (ht : T ⊆ range N) (hs : T.card ≤ 2^s) :
    integrate d s r N T 1 ∈ integrate d s r N T '' Set.Icc (lo d s r T) (hi d s r T) := by
  let I := Set.Icc (lo d s r T) (hi d s r T)
  let A := integrate d s r N T
  have hv : Convex ℝ (A '' I) := (convex_Icc _ _).linear_image A
  have hc : IsClosed (A '' I) := (isCompact_Icc.image (continuous_int d s r N T)).isClosed
  by_contra hn
  obtain ⟨L,u,hl,hu⟩ := geometric_hahn_banach_point_closed hv hc hn
  let f := fun F => L (evals d T F)
  let w := tilt d s r T f
  have he := hl.trans (hu (A w) ⟨w,tilt_mem _ _ _ _ _,rfl⟩)
  unfold A at he
  rw [projection,projection] at he
  simp only [Pi.one_apply,one_mul] at he
  exact he.not_ge (dual r ht hs (score d T L))

/-- Arbitrary target positions, no delayed start. Outside the jointly
valid sets the relative density is zero; on every valid set it differs
from one by at most 2^(-r). All signed cube observables match exactly. -/
theorem universal (d r : ℕ) (ht : T ⊆ range N) (hs : T.card ≤ 2^s) :
    ∃ w ∈ Set.Icc (lo d s r T) (hi d s r T),
      ∀ f : Finset ℕ → ℝ, (∀ n ∈ T, Cube n d f) →
        (draw d s r).E (range N) (fun F => w F*f F) = (draw d s r).E (range N) f := by
  obtain ⟨w,hw,he⟩ := common d r ht hs
  refine ⟨w,hw,?_⟩
  intro f hf
  have hh := congrFun he (⟨f,hf⟩ : Test d T)
  simpa only [integrate,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,evals,Pi.one_apply,mul_one,Coin.E,mul_assoc] using hh

end Erdos749.Moment.Joint
