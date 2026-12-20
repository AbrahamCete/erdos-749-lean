import Erdos749.ExposureExpense

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Arbitrary non-identical inclusion probabilities, with no bound on
the size of the ground set in terms of their sum. -/

variable {d : ℕ} {S : Bits} {e : ℝ}

abbrev Small (d : ℕ) (S : Bits) := ↥(S.powerset.filter fun A => A.card ≤ d)

def vec (d : ℕ) (S : Bits) (F : Bits) : Small d S → ℝ := fun A => query A.val F
def mean (d : ℕ) (S : Bits) (b : Coin) : Small d S → ℝ := fun A => ∏ i ∈ A.val, b.p i

lemma vec_eq (d : ℕ) (S : Bits) (b : Coin) :
    ∑ F ∈ S.powerset, b.wt S F • vec d S F = mean d S b := by
  ext A
  rw [Finset.sum_apply]
  exact b.on_prob (mem_powerset.mp (mem_filter.mp A.property).1)

lemma affine (L : (Small d S → ℝ) →L[ℝ] ℝ) (r : ℝ) (b : Coin) :
    b.E S (fun F => L (vec d S F)-r) = L (mean d S b) - r := by
  have hh := congrArg L (vec_eq d S b)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  simp only [Coin.E,mul_sub,sum_sub_distrib,hh,← Finset.sum_mul,b.wt_sum,one_mul]

lemma affine_interp (h : Width e) (b : Coin) (L : (Small d S → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    Interps h b S d (fun F => L (vec d S F)-r) := by
  intro hi F
  have hh : vec d S F = ∑ i : Fin (d+1), weight e i •
      mean d S (channel hi b (node e i) (node_good h i) F) := by
    ext A
    obtain ⟨hu,hc⟩ := mem_filter.mp A.property
    rw [Finset.sum_apply]
    have he := query_interp hi h b F (mem_powerset.mp hu) hc
    unfold query at he
    simp_rw [Coin.on_prob _ (mem_powerset.mp hu)] at he
    exact he
  have hu : ∑ i : Fin (d+1), weight e i = 1 := by
    simpa using (interpolate h 1 (by simp : Polynomial.natDegree (1:Polynomial ℝ) ≤ d)).symm
  dsimp only
  rw [hh]
  simp only [map_sum,map_smul,smul_eq_mul,affine,mul_sub,sum_sub_distrib,← Finset.sum_mul,
    hu,one_mul]

def shell (e : ℝ) (b : Coin) (S : Bits) := S.powerset.filter (near e (mass b S))

lemma hull (d : ℕ) (h : Width e) (b : Coin) (S : Bits)
    (he : expense d false e (mass b S) + expense d true e (mass b S) ≤ 1/2) :
    mean d S b ∈ convexHull ℝ (↑((shell e b S).image (vec d S)) : Set (Small d S → ℝ)) := by
  let T := (shell e b S).image (vec d S)
  by_contra ht
  obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_point_closed
    (x := mean d S b) (convex_convexHull ℝ (↑T : Set (Small d S → ℝ)))
    ((T.finite_toSet.isCompact_convexHull ℝ).isClosed) ht
  have hh := dual (affine_interp h b L r) he (by
    intro F hF hg
    apply sub_nonneg.mpr
    exact (hr _ (subset_convexHull ℝ (↑T : Set (Small d S → ℝ))
      (show vec d S F ∈ T from mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr hF,hg⟩)))).le)
  rw [affine] at hh
  exact not_lt_of_ge (sub_nonneg.mp hh) hl

/-- All d-wise Bernoulli marginals can be preserved *exactly*, while
forcing relative count error ≤ e everywhere once the mean is large. -/
theorem concentrate (hd : 0 < d) (h : Width e) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (b : Coin) (S : Bits), B ≤ mass b S →
      ∃ v : Draw Bits, v.On (fun F => F ⊆ S ∧ near e (mass b S) F) ∧ matchD d b S v := by
  have ht := (expense_zero d false h).add (expense_zero d true h)
  rw [add_zero] at ht
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨B,(hB B le_rfl).1,?_⟩
  intro b S hm
  obtain ⟨p,hp,hs,hc⟩ := Finset.mem_convexHull.mp (hull d h b S (hB _ hm).2)
  have hi : Set.InjOn (vec d S) (↑(shell e b S) : Set Bits) := by
    intro F hF G hG he
    have hu := mem_powerset.mp (mem_filter.mp hF).1
    have hv := mem_powerset.mp (mem_filter.mp hG).1
    ext i
    by_cases hx : i ∈ S
    · have hh := congrFun he (⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
        by rw [card_singleton]; omega⟩⟩ : Small d S)
      simp only [vec,query,singleton_subset_iff] at hh
      split_ifs at hh <;> norm_num at hh <;> tauto
    · exact iff_of_false (mt (@hu i) hx) (mt (@hv i) hx)
  rw [centerMass_eq_of_sum_1 _ _ hs,sum_image hi] at hc
  rw [sum_image hi] at hs
  refine ⟨Draw.weighted (shell e b S) (fun F => p (vec d S F))
    (fun _ hF => hp _ (mem_image_of_mem _ hF)) hs,Draw.on_weighted _ _ _ _ ?_,?_⟩
  · intro F hF
    exact ⟨mem_powerset.mp (mem_filter.mp hF).1,(mem_filter.mp hF).2⟩
  · intro A hA hcard
    have he := congrFun hc (⟨A,mem_filter.mpr ⟨mem_powerset.mpr hA,hcard⟩⟩ : Small d S)
    rw [Finset.sum_apply] at he
    exact he

end Erdos749.Moment.Exposure
