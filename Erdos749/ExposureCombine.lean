import Erdos749.ExposureInner

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Pass from two subsets of slot indices back to an arbitrary vertex
query, keeping the diagonal and any unused tail independent. -/

variable {n N g k : ℕ} {S T X Y A B F G : Bits}

def used (n) := ends n (slots n)
def free (n N) := range N \ used n

def combine (n : ℕ) (x : Pair) (F : Bits) :=
  x.1 ∪ x.2.image (n - ·) ∪ F

lemma images (h : B ⊆ slots n) : Set.InjOn (n - ·) (↑B : Set ℕ) := by
  intro i hi j hj he
  have := (slot _ _).mp (h hi)
  have := (slot _ _).mp (h hj)
  change n-i = n-j at he
  omega

lemma left_away (ha : A ⊆ slots n) (hb : B ⊆ slots n) :
    Disjoint A (B.image (n - ·)) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨j,hj₀,rfl⟩ := mem_image.mp hj
  have := (slot _ _).mp (ha hi)
  have := (slot _ _).mp (hb hj₀)
  omega

lemma inside_used (ha : A ⊆ slots n) (hb : B ⊆ slots n) :
    A ∪ B.image (n - ·) ⊆ used n := union_subset_union ha (image_subset_image hb)

lemma tail_away (ha : A ⊆ slots n) (hb : B ⊆ slots n) (hf : F ⊆ free n N) :
    Disjoint (A ∪ B.image (n - ·)) F :=
  Disjoint.mono (inside_used ha hb) hf disjoint_sdiff

lemma combine_sub (hn : n < N) (ha : A ⊆ slots n) (hb : B ⊆ slots n) (hf : F ⊆ free n N) :
    combine n (A,B) F ⊆ range N :=
  union_subset ((inside_used ha hb).trans (ends_range hn (subset_refl _))) (hf.trans sdiff_subset)

lemma combine_card (ha : A ⊆ slots n) (hb : B ⊆ slots n) (hf : F ⊆ free n N) :
    (combine n (A,B) F).card = A.card+B.card+F.card := by
  unfold combine
  rw [card_union_of_disjoint (tail_away ha hb hf),card_union_of_disjoint (left_away ha hb),
    card_image_of_injOn (images hb)]

lemma combine_product (ha : A ⊆ slots n) (hb : B ⊆ slots n) (hf : F ⊆ free n N)
    (p : ℕ → ℝ) :
    ∏ i ∈ combine n (A,B) F, p i =
      (∏ i ∈ A, p i) * (∏ i ∈ B, p (n-i)) * ∏ i ∈ F, p i := by
  unfold combine
  rw [prod_union (tail_away ha hb hf),prod_union (left_away ha hb),prod_image (images hb)]

lemma combine_mem (hx : X ⊆ slots n) (hy : Y ⊆ slots n) (hg : G ⊆ free n N)
    {i : ℕ} (hi : i ∈ slots n) :
    (i ∈ combine n (X,Y) G ↔ i ∈ X) ∧ (n-i ∈ combine n (X,Y) G ↔ i ∈ Y) := by
  have hh := ends_test hi (subset_refl _)
  have h₁ : i ∉ G := fun h => (mem_sdiff.mp (hg h)).2 (hh.1.mpr hi)
  have h₂ : n-i ∉ G := fun h => (mem_sdiff.mp (hg h)).2 (hh.2.mpr hi)
  have h₃ : i ∉ Y.image (n - ·) := disjoint_left.mp (left_away (subset_refl _) hy) hi
  have h₄ : n-i ∉ X := fun h => disjoint_left.mp (left_away hx (subset_refl _)) h
    (mem_image_of_mem _ hi)
  have h₅ : n-i ∈ Y.image (n - ·) ↔ i ∈ Y := by
    refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact (images (subset_refl (slots n)) (hy hj) hi he) ▸ hj
  simp only [combine,mem_union,h₁,h₂,h₃,h₄,h₅,or_false,false_or,and_self]

lemma combine_hits (hx : X ⊆ slots n) (hy : Y ⊆ slots n) (hg : G ⊆ free n N) :
    hits n (combine n (X,Y) G) = X ∩ Y := by
  ext i
  by_cases hi : i ∈ slots n
  · have hh := combine_mem hx hy hg hi
    simp [hits,hi,hh]
  simp [hits,hi,show i ∉ X from mt (@hx i) hi]

lemma combine_query (ha : A ⊆ slots n) (hb : B ⊆ slots n) (hf : F ⊆ free n N)
    (hx : X ⊆ slots n) (hy : Y ⊆ slots n) (hg : G ⊆ free n N) :
    query (combine n (A,B) F) (combine n (X,Y) G) = pairQ A B (X,Y) * query F G := by
  have he : combine n (A,B) F ⊆ combine n (X,Y) G ↔ (A ⊆ X ∧ B ⊆ Y) ∧ F ⊆ G := by
    constructor
    · intro h
      refine ⟨⟨fun i hi => (combine_mem hx hy hg (ha hi)).1.mp
        (h ((combine_mem ha hb hf (ha hi)).1.mpr hi)),fun i hi =>
          (combine_mem hx hy hg (hb hi)).2.mp (h ((combine_mem ha hb hf (hb hi)).2.mpr hi))⟩,?_⟩
      intro i hi
      have hh := h (mem_union.mpr (Or.inr hi))
      exact (mem_union.mp hh).resolve_left (fun ht =>
        (mem_sdiff.mp (hf hi)).2 (inside_used hx hy ht))
    exact fun h => union_subset_union (union_subset_union h.1.1
      (image_subset_image h.1.2)) h.2
  simp only [pairQ,query,he]
  split_ifs <;> first | tauto | norm_num

lemma partition (hs : S ⊆ range N) (n) :
    ∃ A ⊆ slots n, ∃ B ⊆ slots n, ∃ F ⊆ free n N, S = combine n (A,B) F := by
  refine ⟨S ∩ slots n,inter_subset_right,(slots n).filter (fun i => n-i ∈ S),
    filter_subset _ _,S \ used n,sdiff_subset_sdiff_left _ hs,?_⟩
  ext i
  constructor
  · intro hi
    by_cases h : i ∈ used n
    · refine mem_union.mpr (.inl (mem_union.mpr ?_))
      rcases mem_union.mp h with hl | hr
      · exact Or.inl (mem_inter.mpr ⟨hi,hl⟩)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      exact Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨hj,hi⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi,h⟩))
  · intro hi
    rcases mem_union.mp hi with h | h
    · rcases mem_union.mp h with h | h
      · exact (mem_inter.mp h).1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    exact (mem_sdiff.mp h).1

end Erdos749.Moment.Exposure
