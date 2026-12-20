import Erdos749.SteinCrossing

/-!
A genuine probability law (no signed masses) on {1,...,30d} has the
first d Poisson factorial moments. This law concerns counts, not a set
of integers. The linear cap comes from the two 3d-point tests for the
dual polynomial rather than a quadrature or a rounded LP solution.
-/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Moment

def tilt (d n : ℕ) : Fin d → ℝ :=
  ((n:ℝ)+1) • sample d n - rate d • sample d (n+1)

lemma tilt_injective {d : ℕ} (hd : 0 < d) : Function.Injective (tilt d) := by
  intro n m he
  have hh := congrFun he ⟨0,hd⟩
  simp [tilt, sample, fall] at hh
  exact hh

theorem hull {d : ℕ} (hd : 0 < d) :
    (0 : Fin d → ℝ) ∈ convexHull ℝ (↑((range (30*d)).image (tilt d)) : Set (Fin d → ℝ)) := by
  let s := (range (30*d)).image (tilt d)
  by_contra h
  obtain ⟨L,u,hl,hr⟩ := geometric_hahn_banach_point_closed
    (x := (0 : Fin d → ℝ)) (convex_convexHull ℝ (↑s : Set (Fin d → ℝ)))
    ((s.finite_toSet.isCompact_convexHull ℝ).isClosed) h
  rw [map_zero] at hl
  refine crossing hd (vanishing L) fun n hn => ?_
  have hi := hl.trans (hr _ (subset_convexHull ℝ (↑s : Set (Fin d → ℝ)) (show tilt d n ∈ s from
    mem_image_of_mem _ (mem_range.mpr hn))))
  rw [tilt, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hi
  exact sub_pos.mp hi

/-- Index n stands for n+1 distinct unordered pairs. -/
structure Law (d g : ℕ) (u : ℝ) (w : ℕ → ℝ) : Prop where
  pos : ∀ n ∈ range g, 0 ≤ w n
  moment : ∀ j ≤ d, ∑ n ∈ range g, w n * fall j (n+1) = u^j

theorem Law.mass {d g : ℕ} {u : ℝ} {w : ℕ → ℝ} (h : Law d g u w) :
    ∑ n ∈ range g, w n = 1 := by
  simpa [fall] using h.moment 0 (Nat.zero_le _)

theorem Law.weaken {d e g : ℕ} {u : ℝ} {w : ℕ → ℝ} (h : Law d g u w)
    (he : e ≤ d) : Law e g u w :=
  ⟨h.pos,fun j hj => h.moment j (hj.trans he)⟩

theorem linear_cap {d : ℕ} (hd : 0 < d) : ∃ w, Law d (30*d) (rate d) w := by
  obtain ⟨p,hp,hs,hc⟩ := Finset.mem_convexHull.mp (hull hd)
  let w := fun n => p (tilt d n)
  have hi := (tilt_injective hd).injOn (s := (range (30*d) : Set ℕ))
  rw [centerMass_eq_of_sum_1 _ _ hs, sum_image hi] at hc
  rw [sum_image hi] at hs
  refine ⟨w,fun n hn => hp _ (mem_image_of_mem _ hn),?_⟩
  intro j hj
  induction j with
  | zero => simpa [w, fall] using hs
  | succ j ih =>
    have he := congrFun hc (⟨j,hj⟩ : Fin d)
    rw [Finset.sum_apply] at he
    simp only [id_eq, Pi.smul_apply, tilt, Pi.sub_apply, sample, smul_eq_mul,
      Pi.zero_apply, mul_sub, sum_sub_distrib] at he
    simp only [fall_step, w]
    rw [pow_succ', ← ih (by omega), mul_sum]
    exact (sub_eq_zero.mp he).trans (sum_congr rfl fun _ _ => by unfold w tilt; ring)

end Erdos749.Moment
