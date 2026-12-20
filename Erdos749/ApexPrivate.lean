import Erdos749.ApexPlant

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

/-! A nonvanishing coefficient in this cube must see the whole
target list. Each omitted target leaves 2d+10 exposed vertices.
A stray target can account for at most eight of them. -/

lemma committed (hd : diff D Y (vacant U A) ≠ 0) (hi : i ∈ Y) (ha : i ∉ A) :
    ∃ m ∈ U, ∃ j ∈ D ∪ Y, i+j=m := by
  by_contra! h
  exact hd (diff_loose hi ha h)

lemma target_sub (hl : U.card ≤ T.card) (hu : Legal D d s U A) (hy : Quiet (D ∪ X) T Y z)
    (he : ∀ m ∈ T, (trail Y Y m).card = 2*d+10)
    (hd : diff D (X ∪ Y) (vacant U A) ≠ 0) : T ⊆ U := by
  by_contra hs
  let f (m) := trail Y Y m ∪ trail Y (D ∪ X) m
  have hh : (T \ U).biUnion (trail Y Y) ⊆ A ∪ (U \ T).biUnion f := by
    intro i hi
    obtain ⟨n,hn,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hn,hnu⟩ := mem_sdiff.mp hn
    have hg := (mem_trail.mp hi).1
    by_cases ha : i ∈ A
    · exact mem_union_left _ ha
    obtain ⟨m,hm,j,hj,hs⟩ := committed hd (mem_union_right _ hg) ha
    rw [← union_assoc] at hj
    have hk : i ∈ f m := by
      rcases mem_union.mp hj with hj|hj
      · exact mem_union_right _ (mem_trail.mpr ⟨hg,j,hj,hs⟩)
      exact mem_union_left _ (mem_trail.mpr ⟨hg,j,hj,hs⟩)
    have ht : m ∉ T := by
      intro ht
      rcases mem_union.mp hk with hk|hk
      · exact hnu ((hy.unique n hn m ht i hi hk).symm ▸ hm)
      rw [hy.cross m ht] at hk
      simp at hk
    exact mem_union_right _ (mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨hm,ht⟩,hk⟩)
  have hv := (card_le_card hh).trans (card_union_le _ _)
  have hc : ((U \ T).biUnion f).card ≤ (T \ U).card*8 := by
    refine (card_biUnion_le_card_mul _ _ 8 ?_).trans (Nat.mul_le_mul_right _
      (card_sdiff_le_card_sdiff_iff.mpr hl))
    intro m hm
    exact (card_union_le _ _).trans
      (Nat.add_le_add (hy.sparse m (mem_sdiff.mp hm).2) (hy.touches m))
  have hdj : (↑(T \ U) : Set ℕ).PairwiseDisjoint (trail Y Y) := by
    intro m hm n hn hne
    refine disjoint_left.mpr fun i hi hj => hne ?_
    exact hy.unique m (mem_sdiff.mp hm).1 n (mem_sdiff.mp hn).1 i hi hj
  rw [card_biUnion hdj, sum_const_nat (fun m hm => he m (mem_sdiff.mp hm).1)] at hv
  have hp : 0 < (T \ U).card := Nat.pos_of_ne_zero
    (fun h => hs (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)))
  have := hu.degree
  nlinarith

lemma vertex_sub (hu : Legal D d s T X) (hy : Quiet (D ∪ X) T Y z)
    (hd : diff D (X ∪ Y) (vacant T A) ≠ 0) : X ⊆ A := by
  intro i hi
  by_contra ha
  obtain ⟨m,hm,j,hj,hs⟩ := committed hd (mem_union_left _ hi) ha
  rw [← union_assoc] at hj
  rcases mem_union.mp hj with hj|hj
  · exact hu.missed _ hm _ (mem_union_right _ hi) _ hj hs
  have hh : j ∈ trail Y (D ∪ X) m := mem_trail.mpr ⟨hj,i,mem_union_right _ hi,by omega⟩
  rw [hy.cross m hm] at hh
  simp at hh

abbrev Query (D : V) (d s : ℕ) := {q : V × V // Legal D d s q.1 q.2}

namespace Query

variable {q p : Query D d s}

def score (q : Query D d s) := (d+1)*q.val.1.card + q.val.2.card

def read (q : Query D d s) : M := vacant q.val.1 q.val.2

lemma force (h : score p ≤ score q) (hy : Quiet (D ∪ q.val.2) q.val.1 Y z)
    (he : ∀ m ∈ q.val.1, (trail Y Y m).card = 2*d+10)
    (hd : diff D (q.val.2 ∪ Y) p.read ≠ 0) : p=q := by
  obtain ⟨⟨U,A⟩,hu⟩ := p
  obtain ⟨⟨T,X⟩,hx⟩ := q
  change (d+1)*U.card+A.card ≤ (d+1)*T.card+X.card at h
  have hl : U.card ≤ T.card := by
    by_contra! g
    have hv := Nat.mul_le_mul_left (d+1) (show T.card+1 ≤ U.card from g)
    rw [mul_add,mul_one] at hv
    have : X.card ≤ d := hx.degree
    omega
  have ht : T ⊆ U := target_sub hl hu hy he hd
  obtain rfl := eq_of_subset_of_card_le ht hl
  have h₁ : X ⊆ A := vertex_sub hx hy hd
  obtain rfl := eq_of_subset_of_card_le h₁ (by omega)
  rfl

end Query

end Erdos749.Moment.Apex
