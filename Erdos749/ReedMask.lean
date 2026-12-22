import Erdos749.ReedPorts

/-! A union of tests costs a single draw; pairwise overlaps suffice for
passing back to a sum with multiplicities. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {I J K : Type*} {A : Finset I} {B : Finset J} {u v : ℕ}

lemma overhead (X : J → Finset K)
    (h : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → #(X i ∩ X j) ≤ u) :
    ∑ i ∈ B, #(X i) ≤ #(B.biUnion X) + #B * #B * u := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have hh := ih fun j hj k hk hn => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hn
    have hw : #(X i ∩ B.biUnion X) ≤ #B * u := by
      rw [inter_biUnion]
      exact card_biUnion_le_card_mul _ _ _ fun j hj => h i (mem_insert_self _ _)
        j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    have hc := card_union_add_card_inter (X i) (B.biUnion X)
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi]
    nlinarith

lemma overhead_mask (X : J → Finset K) (Y : Finset K)
    (h : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → #(X i ∩ X j) ≤ u) :
    ∑ i ∈ B, #(Y ∩ X i) ≤ #(Y ∩ B.biUnion X) + #B * #B * u := by
  rw [inter_biUnion]
  exact overhead _ fun i hi j hj hn =>
    (card_le_card fun _ ha =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ha).1).2,
        (mem_inter.mp (mem_inter.mp ha).2).2⟩).trans (h i hi j hj hn)

variable [Field K] [Fintype K]

def mask (A : Finset I) (B : Finset J) (X : I → J → Finset K) :=
  (base K A).filter fun x => x.2 ∈ B.biUnion (X x.1)

theorem mask_size {X : I → J → Finset K} (h : ∀ i ∈ A, ∀ j ∈ B, #(X i j) ≤ v) :
    mask A B X ⊆ base K A ∧ #(mask A B X) ≤ #A * (#B * v) := by
  refine ⟨filter_subset _ _,?_⟩
  let f (i : I) := (B.biUnion (X i)).image (Prod.mk i)
  have he : mask A B X ⊆ A.biUnion f := by
    intro x hx
    obtain ⟨hm,hx'⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨x.1,(mem_base.mp hm).1,mem_image.mpr ⟨x.2,hx',rfl⟩⟩
  exact (card_le_card he).trans (card_biUnion_le_card_mul _ _ _ fun i hi =>
    card_image_le.trans (card_biUnion_le_card_mul _ _ _ (h i hi)))

theorem mask_price {X : I → J → Finset K} {S : Finset (Vertex I K)}
    (hs : S ⊆ base K A)
    (h : ∀ i ∈ A, ∀ j ∈ B, ∀ j' ∈ B, j ≠ j' → #(X i j ∩ X i j') ≤ u) :
    ∑ i ∈ A, ∑ j ∈ B, #(slice S i ∩ X i j) ≤
      #(S ∩ mask A B X) + #A * (#B * #B * u) := by
  have he : Set.MapsTo (Prod.fst : Vertex I K → I) (↑(S ∩ mask A B X)) (↑A) :=
    fun _ hx => (mem_base.mp (hs (mem_inter.mp hx).1)).1
  rw [card_eq_sum_card_fiberwise he,← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i hi => (overhead_mask _ _ (h i hi)).trans (Nat.add_le_add_right ?_ _)
  refine card_le_card_of_injOn (Prod.mk i) ?_ (fun _ _ _ _ he => congrArg Prod.snd he)
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  have hh := mem_slice.mp h₁
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨hh,mem_filter.mpr ⟨hs hh,h₂⟩⟩,rfl⟩

end Erdos749.Reed
