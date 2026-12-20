import Erdos749.CubeSeparation

/-!
Primal form: at every target, even at the initial ones, there is a
distribution on actual sets satisfying its coverage and cap constraints,
with the SAME d-wise product inclusion probabilities for all targets.
Only the marginals, not the distribution itself, are asserted common.
-/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Moment

def fibre (d n N : ℕ) := (range N).powerset.filter (good d n)

abbrev Small (d N : ℕ) := ↥((range N).powerset.filter fun D => D.card ≤ d)

def feature (d N : ℕ) (F : Finset ℕ) : Small d N → ℝ :=
  fun D => if D.val ⊆ F then 1 else 0

def desired (d N : ℕ) : Small d N → ℝ :=
  fun D => ∏ i ∈ D.val, (envelope (floorSize d)).p i

lemma feature_local (d N : ℕ) (D : Small d N) : localScore d (fun F => feature d N F D) := by
  refine ⟨D.val,(mem_filter.mp D.property).2,?_⟩
  intro F G he
  have hh : D.val ⊆ F ↔ D.val ⊆ G := by
    rw [← inter_eq_right, he, inter_eq_right]
  simp only [feature,hh]

lemma feature_score (n d N : ℕ) (L : (Small d N → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    Cube n d (fun F => L (feature d N F) - r) := by
  intro F B hb hl
  have he : ∑ U ∈ B.powerset, (-1:ℝ)^U.card • feature d N (F ∪ ends n U) = 0 := by
    ext D
    rw [Finset.sum_apply]
    exact (feature_local d N D).cube n F B hb hl
  have hc : Cube n d (fun _ => r) :=
    localScore.cube ⟨∅,by simp,fun _ _ _ => rfl⟩ _
  have hx := congrArg L he
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hx
  simp only [mul_sub,sum_sub_distrib,hx,hc F B hb hl,sub_zero]

lemma feature_E (d N : ℕ) (L : (Small d N → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    (envelope (floorSize d)).E (range N) (fun F => L (feature d N F) - r) =
      L (desired d N) - r := by
  let b := envelope (floorSize d)
  have he : ∑ F ∈ (range N).powerset, b.wt (range N) F • feature d N F = desired d N := by
    ext D
    rw [Finset.sum_apply]
    exact b.on_prob (mem_powerset.mp (mem_filter.mp D.property).1)
  have hm := congrArg L he
  simp only [map_sum, map_smul, smul_eq_mul] at hm
  change b.E _ _ = _
  rw [Coin.E]
  simp only [mul_sub, sum_sub_distrib, hm, ← Finset.sum_mul, b.wt_sum, one_mul]

theorem feature_hull {n N : ℕ} (d : ℕ) (hn : n < N) :
    desired d N ∈ convexHull ℝ (↑((fibre d n N).image (feature d N)) : Set (Small d N → ℝ)) := by
  let S := (fibre d n N).image (feature d N)
  by_contra ht
  obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_point_closed
    (x := desired d N) (convex_convexHull ℝ (↑S : Set (Small d N → ℝ)))
    ((S.finite_toSet.isCompact_convexHull ℝ).isClosed) ht
  have he := one_fibre hn (feature_score n d N L r) (by
    intro F hF hg
    apply sub_nonneg.mpr
    exact (hr _ (subset_convexHull ℝ (↑S : Set (Small d N → ℝ))
      (show feature d N F ∈ S from
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr hF,hg⟩)))).le)
  rw [feature_E] at he
  exact not_lt_of_ge (sub_nonneg.mp he) hl

lemma feature_inj {d n N : ℕ} (hd : 0 < d) :
    Set.InjOn (feature d N) (↑(fibre d n N) : Set (Finset ℕ)) := by
  intro F hF G hG he
  have h₁ := mem_powerset.mp (mem_filter.mp hF).1
  have h₂ := mem_powerset.mp (mem_filter.mp hG).1
  ext i
  by_cases hi : i ∈ range N
  · have hh := congrFun he (⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
      by rw [card_singleton]; omega⟩⟩ : Small d N)
    simp only [feature,singleton_subset_iff] at hh
    split_ifs at hh <;> norm_num at hh <;> tauto
  · exact iff_of_false (mt (@h₁ i) hi) (mt (@h₂ i) hi)

/-- All targets, finite and exact. Each weight function may depend on n. -/
theorem local_marginals {d n N : ℕ} (hd : 0 < d) (hn : n < N) :
    ∃ w : Finset ℕ → ℝ, (∀ F ∈ fibre d n N, 0 ≤ w F) ∧
      ∑ F ∈ fibre d n N, w F = 1 ∧
      ∀ D ⊆ range N, D.card ≤ d →
        ∑ F ∈ fibre d n N, (if D ⊆ F then w F else 0) =
          ∏ i ∈ D, (envelope (floorSize d)).p i := by
  obtain ⟨p,hp,hs,hc⟩ := Finset.mem_convexHull.mp (feature_hull d hn)
  have hi := feature_inj (N := N) (n := n) hd
  rw [centerMass_eq_of_sum_1 _ _ hs, sum_image hi] at hc
  rw [sum_image hi] at hs
  refine ⟨fun F => p (feature d N F),fun F hF => hp _ (mem_image_of_mem _ hF),hs,?_⟩
  intro D hD hcard
  have he := congrFun hc (⟨D,mem_filter.mpr ⟨mem_powerset.mpr hD,hcard⟩⟩ : Small d N)
  rw [Finset.sum_apply] at he
  simpa only [id_eq,Pi.smul_apply,smul_eq_mul,feature,desired,mul_ite,mul_one,mul_zero] using he

end Erdos749.Moment
