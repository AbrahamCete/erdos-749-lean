import Erdos749.PoissonLaw

/-!
The linear-cap law is robust to small perturbations of all its moments.
A weak supporting functional is already impossible: its values on the
first d rows of the triangular falling-factorial matrix have to vanish.
-/

open Filter Finset Metric
open scoped Topology Classical
noncomputable section
namespace Erdos749.Moment

lemma sample_total {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (h : ∀ i < d, L (sample d i) = 0) : L = 0 := by
  let B := Pi.basisFun ℝ (Fin d)
  have expand (x : Fin d → ℝ) : ∑ i, x i * L (B i) = L x := by
    simpa [B, map_sum, Pi.basisFun_repr, smul_eq_mul] using congrArg L (B.sum_repr x)
  have hz (i : Fin d) : L (B i) = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he := h i i.isLt
      rw [← expand, Finset.sum_eq_single i] at he
      · have hp : 0 < sample d i i := by
          unfold sample fall
          exact_mod_cast Nat.descFactorial_pos.mpr (le_refl _)
        exact (mul_eq_zero.mp he).resolve_left hp.ne'
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hj|hj
        · rw [ih _ hj, mul_zero]
        · simp [sample, fall, Nat.descFactorial_eq_zero_iff_lt.mpr (Fin.mk_lt_mk.mp hj)]
      · simp
  ext x
  simpa [hz] using (expand x).symm

lemma straddle {d : ℕ} (hd : 0 < d) {L : (Fin d → ℝ) →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ n < 30*d, L (tilt d n) < 0 := by
  by_contra! h
  apply hL
  apply sample_total
  have hh (n : ℕ) (hn : n < 30*d) :
      rate d * L (sample d (n+1)) ≤ ((n:ℝ)+1) * L (sample d n) := by
    simpa only [tilt, map_sub, map_smul, smul_eq_mul, sub_nonneg] using h n hn
  exact fun n hn => weak_crossing hd (vanishing L) hh n (by omega)

lemma full_hull {d : ℕ} {S : Finset (Fin d → ℝ)} (hS : S.Nonempty)
    (h : ∀ L : (Fin d → ℝ) →L[ℝ] ℝ, L ≠ 0 → ∃ v ∈ S, L v < 0) :
    convexHull ℝ (↑S : Set (Fin d → ℝ)) ∈ 𝓝 (0 : Fin d → ℝ) := by
  let V := Fin d → ℝ
  let D := (Fin d → ℝ) →L[ℝ] ℝ
  let O : Set (D × V) := ⋃ v ∈ S, {z : D × V | z.1 v < z.1 z.2}
  have ho : IsOpen O := by
    apply isOpen_iUnion
    intro v
    exact isOpen_iUnion fun _ =>
      isOpen_lt (continuous_fst.clm_apply continuous_const) (continuous_fst.clm_apply continuous_snd)
  have hp : sphere (0:D) 1 ×ˢ {(0:V)} ⊆ O := by
    rintro ⟨L,x⟩ ⟨hl,hx⟩
    change x = 0 at hx
    subst x
    have hl' : L ≠ 0 := by
      intro hz
      simp [hz] at hl
    obtain ⟨v,hv,hh⟩ := h L hl'
    exact Set.mem_iUnion₂.mpr ⟨v,hv,by simpa using hh⟩
  obtain ⟨U,W,_,hoW,hU,hW,hw⟩ := generalized_tube_lemma
    (isCompact_sphere _ _) isCompact_singleton ho hp
  refine Filter.mem_of_superset (hoW.mem_nhds (hW (Set.mem_singleton _))) ?_
  intro x hx
  by_contra hc
  obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_point_closed
    (x := x) (convex_convexHull ℝ (↑S : Set V))
    ((S.finite_toSet.isCompact_convexHull ℝ).isClosed) hc
  have he (v) (hv : v ∈ S) := hl.trans (hr _ (subset_convexHull ℝ (↑S : Set V) hv))
  have hl' : L ≠ 0 := by
    obtain ⟨v,hv⟩ := hS
    intro hz
    simpa [hz] using he v hv
  have hn : 0 < ‖L‖ := norm_pos_iff.mpr hl'
  have hu : ‖L‖⁻¹ • L ∈ U := by
    apply hU
    simp [Metric.mem_sphere, dist_zero_right, norm_smul, hn.ne']
  obtain ⟨v,hv,hlt⟩ := Set.mem_iUnion₂.mp (hw (Set.mk_mem_prod hu hx))
  change (‖L‖⁻¹ • L) v < (‖L‖⁻¹ • L) x at hlt
  simp only [smul_apply, smul_eq_mul] at hlt
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (he v hv).le (inv_nonneg.mpr hn.le)))) hlt

theorem interior_hull {d : ℕ} (hd : 0 < d) :
    convexHull ℝ (↑((range (30*d)).image (tilt d)) : Set (Fin d → ℝ)) ∈ 𝓝 (0 : Fin d → ℝ) := by
  apply full_hull
  · exact (nonempty_range_iff.mpr (by omega : 30*d ≠ 0)).image _
  · intro L hl
    obtain ⟨n,hn,hh⟩ := straddle hd hl
    exact ⟨_,mem_image_of_mem _ (mem_range.mpr hn),hh⟩

end Erdos749.Moment
