import Erdos749.ReedMatch

/-!
For a graph on the sample space, first spend the cost of disjoint
two-edge paths; only a matching remains. This avoids multiplying the
ordinary edge bill by the degree of the graph.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Draw
variable {V : Type*}

abbrev Net (V : Type*) := Finset (Finset V)

def live (G : Net V) (S : Finset V) := G.filter fun e => e ⊆ S
def atPoint (G : Net V) (x : V) := G.filter fun e => x ∈ e

@[simp] theorem mem_live {G : Net V} {e S : Finset V} :
    e ∈ live G S ↔ e ∈ G ∧ e ⊆ S := mem_filter

@[simp] theorem mem_atPoint {G : Net V} {e : Finset V} {x : V} :
    e ∈ atPoint G x ↔ e ∈ G ∧ x ∈ e := mem_filter

/-- All two-edge unions of cardinality three, centered in a ground set. -/
def forks (G : Net V) (T : Finset V) : Net V :=
  (T.biUnion fun x => ((atPoint G x) ×ˢ (atPoint G x)).image
    fun p => p.1 ∪ p.2).filter fun f => #f = 3

variable {G : Net V} {S T : Finset V} {d : ℕ}

theorem mem_forks {f : Finset V} :
    f ∈ forks G T ↔ (∃ x ∈ T, ∃ a ∈ atPoint G x, ∃ b ∈ atPoint G x, a ∪ b = f) ∧
        #f = 3 := by
  simp [forks]
  grind

lemma forks_of_meet {a b : Finset V}
    (ha : a ∈ G) (hb : b ∈ G) (hT : a ⊆ T)
    (ca : #a = 2) (cb : #b = 2) (hne : a ≠ b) (hi : ¬Disjoint a b) :
    a ∪ b ∈ forks G T := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hi
  refine mem_forks.mpr ⟨⟨x,hT hx,a,mem_atPoint.mpr ⟨ha,hx⟩,b,
    mem_atPoint.mpr ⟨hb,hy⟩,rfl⟩,?_⟩
  have hc := card_union_add_card_inter a b
  have hp := card_pos.mpr (show (a ∩ b).Nonempty from ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
  have hl : #(a ∩ b) < 2 := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega : #a ≤ #(a ∩ b))).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  omega

lemma forks_bound (hd : ∀ x ∈ T, #(atPoint G x) ≤ d) :
    #(forks G T) ≤ #T * (d*d) := by
  apply (card_filter_le _ _).trans
  refine card_biUnion_le_card_mul _ _ _ fun x hx => card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (hd x hx) (hd x hx)

lemma forks_inside (h : ∀ a ∈ G, a ⊆ T) {b : Finset V} (hb : b ∈ forks G T) :
    b ⊆ T := by
  obtain ⟨⟨_,_,u,hu,v,hv,rfl⟩,_⟩ := mem_forks.mp hb
  exact union_subset (h u (mem_atPoint.mp hu).1) (h v (mem_atPoint.mp hv).1)

lemma packing (F : Net V) : ∃ J ∈ lists F id, (∀ a ∈ J, a ⊆ S) ∧
    ∀ a ∈ live F S, Disjoint a (J.biUnion id) → a ∈ J := by
  have hn : (lists (live F S) id).Nonempty := ⟨∅,by simp⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image _ card hn
  obtain ⟨h₁,h₂⟩ := (mem_lists _ _).mp hJ
  refine ⟨J,(mem_lists _ _).mpr ⟨fun _ ha => (mem_live.mp (h₁ ha)).1,h₂⟩,
    fun _ ha => (mem_live.mp (h₁ ha)).2,?_⟩
  intro a ha hi
  by_contra hnj
  have hm : insert a J ∈ lists (live F S) id := by
    refine (mem_lists _ _).mpr ⟨insert_subset ha h₁,?_⟩
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨h₂,fun b hb _ => Disjoint.mono_right (subset_biUnion_of_mem id hb) hi⟩
  have hh := hmax _ hm
  rw [card_insert_of_notMem hnj] at hh
  omega

/-- A deterministic partition estimate, without a probability hypothesis. -/
theorem prune (ht : ∀ a ∈ G, a ⊆ T) (hc : ∀ a ∈ G, #a = 2)
    (hd : ∀ x ∈ T, #(atPoint G x) ≤ d) (S : Finset V) :
    ∃ J ∈ lists (forks G T) id, (∀ a ∈ J, a ⊆ S) ∧
      ∃ L ∈ lists G id, (∀ a ∈ L, a ⊆ S) ∧ #(live G S) ≤ #L + #J * 3 * d := by
  obtain ⟨J,hj,hjs,hmax⟩ := packing (S:=S) (forks G T)
  let W := J.biUnion id
  let L := (live G S).filter fun a => Disjoint a W
  have hsub : J ⊆ forks G T := ((mem_lists _ _).mp hj).1
  have hWt : W ⊆ T := biUnion_subset.mpr fun _ h => forks_inside ht (hsub h)
  have hW : #W ≤ #J * 3 := card_biUnion_le_card_mul _ _ _ fun a h =>
    (mem_forks.mp (hsub h)).2.le
  have hp : (L : Set (Finset V)).PairwiseDisjoint id := by
    intro a ha b hb hn
    obtain ⟨ha',haW⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hb',hbW⟩ := mem_filter.mp (mem_coe.mp hb)
    obtain ⟨haG,haS⟩ := mem_live.mp ha'
    obtain ⟨hbG,hbS⟩ := mem_live.mp hb'
    change Disjoint a b
    by_contra hi
    have hu := forks_of_meet haG hbG (ht a haG) (hc a haG) (hc b hbG) hn hi
    have he := hmax _ (mem_live.mpr ⟨hu,union_subset haS hbS⟩)
      (disjoint_union_left.mpr ⟨haW,hbW⟩)
    have h₁ : a ∪ b ⊆ W := subset_biUnion_of_mem id he
    have h₂ : a ⊆ W := subset_union_left.trans h₁
    have hx := disjoint_self.mp (Disjoint.mono_right h₂ haW)
    have := hc a haG
    simp [hx] at this
  refine ⟨J,hj,hjs,L,(mem_lists _ _).mpr ⟨fun _ ha =>
    (mem_live.mp (mem_filter.mp ha).1).1,hp⟩,fun _ ha =>
      (mem_live.mp (mem_filter.mp ha).1).2,?_⟩
  have hl : live G S ⊆ L ∪ W.biUnion (atPoint G) := by
    intro a ha
    by_cases h : Disjoint a W
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hy,mem_atPoint.mpr ⟨(mem_live.mp ha).1,hx⟩⟩)
  exact (card_le_card hl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_biUnion_le_card_mul _ _ _ fun x hx => hd x (hWt hx)).trans
      (Nat.mul_le_mul_right _ hW)) _))

end Draw

end Erdos749.Reed
