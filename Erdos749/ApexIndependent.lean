import Erdos749.ApexPrivate

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

def trim (D : V) (C : ℕ) : M →ₗ[ℝ] M where
  toFun f F := if D ⊆ F ∧ cap C F then f F else 0
  map_add' f g := by ext F; simp;split <;> simp
  map_smul' c f := by ext F; simp

lemma diff_trim {f : M} (h : cap C (D ∪ Y)) :
    diff D Y (trim D C f) = diff D Y f := by
  apply diff_cong
  intro F hd hf
  change (if D ⊆ F ∧ cap C F then f F else 0) = _
  simp [hd,h.sub hf]

def recording (C : ℕ) (q : Query D d s) := trim D C q.read

lemma triangular (h : Ground D C d s z) (q : Query D d s) :
    ∃ B, diff D B (recording (C+4*d+18) q) ≠ 0 ∧
      ∀ p : Query D d s, p.score ≤ q.score → p ≠ q →
        diff D B (recording (C+4*d+18) p) = 0 := by
  obtain ⟨Y,hy,he,hv⟩ := plant h q.property
  have hc := safe h q.property hy he
  refine ⟨q.val.2 ∪ Y,?_,?_⟩
  · rw [recording,diff_trim hc]
    exact hv
  intro p hp hne
  rw [recording,diff_trim hc]
  by_contra hd
  exact hne (Query.force hp hy he hd)

/-- No hidden linear relations among the admissible products of up
to d vertex bits and up to 2^s actual hole indicators, on the full
globally capped domain containing the finite core. -/
theorem independent (h : Ground D C d s z) :
    LinearIndependent ℝ (recording (D := D) (d := d) (s := s) (C+4*d+18)) := by
  rw [linearIndependent_iff']
  intro S f he p hp
  by_contra hf
  let L := S.filter fun q => f q ≠ 0
  obtain ⟨q,hq,hw⟩ := exists_max_image L Query.score ⟨p,mem_filter.mpr ⟨hp,hf⟩⟩
  obtain ⟨hq,hg⟩ := mem_filter.mp hq
  obtain ⟨B,hv,hh⟩ := triangular h q
  apply_fun diff D B at he
  rw [map_sum,map_zero,sum_eq_single_of_mem q hq,map_smul,smul_eq_mul] at he
  · exact (mul_ne_zero hg hv) he
  intro i hi hne
  by_cases hc : f i = 0
  · simp [hc]
  rw [map_smul,hh _ (hw _ (mem_filter.mpr ⟨hi,hc⟩)) hne,smul_zero]

lemma prescribe (h : Ground D C d s z) (w : Query D d s → ℝ) :
    ∃ L : M →ₗ[ℝ] ℝ, ∀ q : Query D d s, L (recording (C+4*d+18) q) = w q := by
  have hl := independent h
  let B := (recording (D := D) (d := d) (s := s) (C+4*d+18))
  let f := (Finsupp.linearCombination ℝ w).comp hl.repr
  obtain ⟨L,hL⟩ := LinearMap.exists_extend f
  refine ⟨L,fun q => ?_⟩
  let x : Submodule.span ℝ (Set.range B) := ⟨B q,Submodule.subset_span (Set.mem_range_self q)⟩
  have he := DFunLike.congr_fun hL x
  change L (B q) = _
  change L (B q) = Finsupp.linearCombination ℝ w (hl.repr x) at he
  rw [he,hl.repr_eq_single q x rfl,Finsupp.linearCombination_single,one_smul]

end Erdos749.Moment.Apex
