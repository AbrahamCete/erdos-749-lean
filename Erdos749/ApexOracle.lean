import Erdos749.ApexIndependent

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

/-! Extend exact low moments on the capped domain. No positivity is
asserted for an arbitrary test. The bits for missed sums here are
functions of the vertices, not formal extra Boolean variables. -/

abbrev Form := M →ₗ[ℝ] ℝ

structure Oracle (D : V) (C d s : ℕ) (p : ℕ → ℝ) (L : Form) : Prop where
  restrict : ∀ {f g : M}, (∀ F, D ⊆ F → cap C F → f F = g F) → L f = L g
  eval : ∀ {T X : V}, T.card ≤ 2^s → X.card ≤ d →
    L (vacant T X) = if T = ∅ then ∏ i ∈ X \ D, p i else 0

lemma erase_core (hd : D ⊆ F) (T X) :
    vacant T X F = vacant T (X \ D) F := by
  have he : X ⊆ F ↔ X \ D ⊆ F := by
    refine ⟨fun h => sdiff_subset.trans h,fun h i hi => ?_⟩
    by_cases hh : i ∈ D
    · exact hd hh
    exact h (mem_sdiff.mpr ⟨hi,hh⟩)
  simp [vacant,he]

theorem oracle (h : Ground D C d s z) (p : ℕ → ℝ) :
    ∃ L, Oracle D (C+4*d+18) d s p L := by
  obtain ⟨L,hL⟩ := prescribe h fun q =>
    if q.val.1 = ∅ then ∏ i ∈ q.val.2, p i else 0
  let R := C+4*d+18
  let E := L.comp (trim D R)
  have he : ∀ {f g : M}, (∀ F, D ⊆ F → cap R F → f F = g F) → E f = E g := by
    intro f g hh
    apply congrArg L
    ext F
    change (if D ⊆ F ∧ cap R F then f F else 0) = if D ⊆ F ∧ cap R F then g F else 0
    split
    · next hu => exact hh F hu.1 hu.2
    rfl
  refine ⟨E,he,?_⟩
  intro T X ht hx
  rw [he fun F hd _ => erase_core hd T X]
  by_cases hu : Omit T (D ∪ (X \ D))
  · have hg : Legal D d s T (X \ D) :=
      ⟨disjoint_sdiff,hu,ht,(card_le_card sdiff_subset).trans hx⟩
    exact hL ⟨(T,X \ D),hg⟩
  have hn : T ≠ ∅ := by rintro rfl;exact hu (by simp [Omit])
  have hg : E (vacant T (X \ D)) = E 0 := by
    apply he
    intro F hd _
    have hf : ¬(X \ D ⊆ F ∧ Omit T F) := fun g => hu (g.2.sub (union_subset hd g.1))
    simp only [vacant,ite_eq_right_iff,Pi.zero_apply]
    exact fun g => False.elim (hf g)
  rw [hg,map_zero]
  simp [hn]

variable {L : Form} {p : ℕ → ℝ}

lemma Oracle.read (h : Oracle D C d s p L) (hx : X.card ≤ d) :
    L (Marked.test X) = ∏ i ∈ X \ D, p i := by
  rw [← vacant_empty,h.eval (by simp) hx]
  simp

lemma Oracle.unit (h : Oracle D C d s p L) : L (fun _ => 1) = 1 := by
  have h₁ := h.read (X := ∅) (by simp)
  have hu : Marked.test ∅ = fun _ => 1 := by ext F; simp [Marked.test]
  simpa [hu] using h₁

lemma Oracle.holes (h : Oracle D C d s p L) (ht : T.card ≤ 2^s) (ht' : T.Nonempty)
    (hx : X.card ≤ d) : L (vacant T X) = 0 := by
  simp [h.eval ht hx,ht'.ne_empty]

/-- Restrict one global signed functional to a finite prefix. -/
def cut (L : Form) (N : ℕ) : Form where
  toFun f := L fun F => f (F ∩ range N)
  map_add' f g := by
    change L ((fun F => f (F ∩ range N)) + fun F => g (F ∩ range N)) = _
    rw [map_add]
  map_smul' c f := by
    change L (c • fun F => f (F ∩ range N)) = _
    rw [map_smul]
    rfl

theorem projective (L : Form) (hm : m ≤ n) (f : M) :
    cut L n (fun F => f (F ∩ range m)) = cut L m f := by
  apply congrArg L
  ext F
  simp [inter_assoc,inter_eq_right.mpr (range_mono hm)]

lemma Oracle.supported (h : Oracle D C d s p L) {f g : M}
    (hu : ∀ F ⊆ range n, cap C F → f F = g F) :
    cut L n f = cut L n g :=
  h.restrict fun _ _ hf => hu _ inter_subset_right (hf.sub inter_subset_left)

lemma prefix_vacant (L : Form) (ht : T ⊆ range n) (hx : X ⊆ range n) :
    cut L n (vacant T X) = L (vacant T X) := by
  apply congrArg L
  ext F
  have he : (X ⊆ F ∩ range n) ↔ X ⊆ F :=
    ⟨fun g => g.trans inter_subset_left,fun g => subset_inter g hx⟩
  have hg : Omit T (F ∩ range n) ↔ Omit T F := by
    refine ⟨?_,fun g => g.sub inter_subset_left⟩
    intro h m hm i hi j hj hs
    have := mem_range.mp (ht hm)
    exact h _ hm _ (mem_inter.mpr ⟨hi,mem_range.mpr (by omega)⟩)
      _ (mem_inter.mpr ⟨hj,mem_range.mpr (by omega)⟩) hs
  simp [vacant,he,hg]

end Erdos749.Moment.Apex
