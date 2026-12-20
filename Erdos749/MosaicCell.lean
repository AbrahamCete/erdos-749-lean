import Erdos749.MosaicPositive

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
A patch records all strict pairs at each chosen target, together
with arbitrary additional membership bits. The observed patterns,
not just their first few moments, have nonnegative mass.
-/

variable {a : Coin} {δ σ η : ℝ} {T X D F G B : V} {s R L n : ℕ}

def view (T B F : V) : V × (ℕ → V) :=
  (F ∩ B,fun n => if n ∈ T then hits n F else ∅)

def baseSet (T B F : V) :=
  F ∩ B ∪ T.biUnion fun n => ends n (hits n F)

def cell (T B F : V) : M := fun G => if view T B F = view T B G then 1 else 0

lemma view_eq : view T B F = view T B G ↔ F ∩ B = G ∩ B ∧ stable T F G := by
  simp only [view,Prod.mk.injEq,stable,funext_iff]
  refine and_congr_right fun _ => ⟨fun h n hn => ?_,fun h n => ?_⟩
  · simpa only [ite_eq_left hn] using h n
  by_cases hn : n ∈ T
  · simp [hn,h _ hn]
  · simp [hn]

lemma ends_hits (F : V) (n) : ends n (hits n F) ⊆ F := by
  apply union_subset (fun _ hi => (mem_filter.mp hi).2.1)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2.2

lemma chosen (T B F : V) : baseSet T B F ⊆ F :=
  union_subset inter_subset_left (biUnion_subset.mpr fun n _ => ends_hits F n)

lemma chosen_stable (T B F : V) : stable T (baseSet T B F) F := by
  intro n hn
  apply Subset.antisymm (hits_grow (chosen T B F) n)
  have he : ends n (hits n F) ⊆ baseSet T B F :=
    fun _ hi => mem_union_right _ (mem_biUnion.mpr ⟨n,hn,hi⟩)
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,he (mem_union_left _ hi),
    he (mem_union_right _ (mem_image_of_mem _ hi))⟩

lemma chosen_size (T B : V) (hs : Safe F) :
    (baseSet T B F).card + (B \ F).card ≤ B.card + 8*T.card := by
  have he (n) (_ : n ∈ T) : (ends n (hits n F)).card ≤ 8 := by
    have := hs n
    rw [r,ordered] at this
    rw [ends_card (show hits n F ⊆ slots n from filter_subset _ _)]
    unfold count at this
    omega
  have hh := card_biUnion_le.trans (sum_le_sum he)
  rw [sum_const,smul_eq_mul] at hh
  have hc : (F ∩ B).card + (B \ F).card = B.card := by
    rw [inter_comm,add_comm,card_sdiff_add_card_inter]
  have hg := card_union_le (F ∩ B) (T.biUnion fun n => ends n (hits n F))
  unfold baseSet;omega

lemma cell_formula (T B F : V) :
    cell T B F = atom T (B \ F) (baseSet T B F) := by
  ext G
  have he := chosen_stable T B F
  have hh : view T B F = view T B G ↔ State T (baseSet T B F) G ∧ Disjoint (B \ F) G := by
    rw [view_eq]
    constructor
    · rintro ⟨hb,hg⟩
      refine ⟨⟨union_subset ?_ (biUnion_subset.mpr fun n hn => ?_),
        fun n hn => (he n hn).trans (hg n hn)⟩,?_⟩
      · rw [hb]; exact inter_subset_left
      · rw [hg _ hn]; exact ends_hits G _
      exact disjoint_left.mpr fun i hi hu =>
        (mem_sdiff.mp hi).2 (mem_inter.mp (hb.symm ▸
          (show i ∈ G ∩ B from mem_inter.mpr ⟨hu,(mem_sdiff.mp hi).1⟩))).1
    rintro ⟨⟨hf,hg⟩,hd⟩
    refine ⟨?_,fun n hn => (he n hn).symm.trans (hg n hn)⟩
    refine Subset.antisymm (fun _ hi => mem_inter.mpr
      ⟨hf (mem_union_left _ hi),(mem_inter.mp hi).2⟩) ?_
    intro i hi
    obtain ⟨hg',hb⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨by
      by_contra hf'
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hb,hf'⟩) hg',hb⟩
  simp only [atom,cell,hh]

lemma Stock.cell_nonneg (h : Stock a s R δ σ) (ht : T ⊆ range L) (hhT : T.card ≤ s)
    (hb : B ⊆ range L) (hs : B.card + 16*T.card ≤ R)
    (hf : F ⊆ range L) (hc : Safe F) : 0 ≤ E a R (range L) (cell T B F) := by
  rw [cell_formula]
  apply h.positive_atom ht hhT ((chosen _ _ _).trans hf) (sdiff_subset.trans hb)
  · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (chosen _ _ _ hj)
  have := chosen_size T B hc;omega

end Erdos749.Moment.Mosaic
