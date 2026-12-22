import Erdos749.CoralVane

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

def spread (d m : ℕ) := m*m*d+1

namespace Pace
variable (q : Pace)

lemma miss (hd : 0 < d) {x y : S} (h : x ≠ y) (N : ℕ) :
    #{j ∈ range N | q.read hd j x = q.read hd j y} < d := by
  by_contra! hh
  obtain ⟨B,hb,hc⟩ := Finset.exists_subset_card_eq hh
  let e : Fin d ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hc])
  have hs : Function.Injective (fun i => q.seed ^ (e i).val) :=
    q.seed_inj.comp (Subtype.val_injective.comp e.injective)
  have he : (fun i => q.vane hd x i - q.vane hd y i) = 0 := by
    apply no_kernel hs
    intro i
    have hh := (mem_filter.mp (hb (e i).property)).2
    unfold read at hh
    simp only [mul_sub,sum_sub_distrib,hh,sub_self]
  apply h
  apply q.vane_inj hd
  exact funext fun i => sub_eq_zero.mp (congrFun he i)

/-- A finite list of reads separates every small sample, with a different
read allowed for each sample. -/
theorem lens (hd : 0 < d) {Z : Finset S} (hz : Z.card ≤ m) :
    ∃ j : Fin (spread d m), Set.InjOn (q.read hd j.val) (↑Z : Set S) := by
  let N := spread d m
  let ban (p : S × S) := if p.1 = p.2 then ∅ else
    (range N).filter (fun j => q.read hd j p.1 = q.read hd j p.2)
  have h (p : S × S) (_ : p ∈ Z ×ˢ Z) : (ban p).card ≤ d := by
    unfold ban; split
    · simp
    · rename_i h; exact (q.miss hd h _).le
  have hc : #((Z ×ˢ Z).biUnion ban) < (range N).card := by
    apply (card_biUnion_le_card_mul _ _ _ h).trans_lt
    rw [card_product,card_range]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul hz hz))
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨⟨j,mem_range.mp hj⟩, ?_⟩
  intro x hx y hy he
  by_contra hne
  apply hj'
  apply mem_biUnion.mpr
  refine ⟨(x,y),mem_product.mpr ⟨hx,hy⟩, ?_⟩
  simp only [ban,hne, ↓reduceIte]
  exact mem_filter.mpr ⟨hj,he⟩

/-- All auxiliary parameters needed to express a read in conjugate coordinates. -/
def kit (hd : 0 < d) : Finset S :=
  insert q.seed ((range d).image (fun i => q.turn i (q.gen hd)))

lemma kit_card (hd : 0 < d) : (q.kit hd).card ≤ d+1 := by
  apply (card_insert_le _ _).trans; gcongr; exact card_image_le.trans (card_range _).le

def seen (d : ℕ) (L : Subfield S) (x : S) := ∀ j < d, q.turn j x ∈ L

lemma read_mem {L : Subfield S} {x : S} (hd : 0 < d) (hk : ∀ a ∈ q.kit hd, a ∈ L)
    (hx : q.seen d L x) (j : ℕ) : q.read hd j x ∈ L := by
  have hs : q.seed ∈ L := hk _ (mem_insert_self ..)
  apply Subfield.sum_mem; intro i _
  refine L.mul_mem (L.pow_mem (L.pow_mem hs _) _) ?_
  unfold vane trace
  apply Subfield.sum_mem; intro k h
  rw [map_mul,map_pow]
  exact L.mul_mem (L.pow_mem (hk _ (mem_insert_of_mem
    (mem_image.mpr ⟨k,h,rfl⟩))) _) (hx k (mem_range.mp h))

end Pace

end Erdos749.Coral
