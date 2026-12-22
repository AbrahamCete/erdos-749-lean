import Erdos749.SoundFare

/-! Ordered contacts, and two ways of paying for their occupied edges. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

open Draw Real
variable {V : Type*}

abbrev Arrows (V : Type*) := Finset (V × V)
def tails (A : Arrows V) (x : V) := A.filter fun z => z.1=x
def heads (A : Arrows V) (x : V) := A.filter fun z => z.2=x
def occupied (A : Arrows V) (S : Finset V) := A.filter fun z => z.1 ∈ S ∧ z.2 ∈ S
def ends (z : V × V) : Finset V := {z.1,z.2}
def net (A : Arrows V) : Net V := A.image ends

structure Plain (T : Finset V) (d : ℕ) (A : Arrows V) : Prop where
  inside : ∀ z ∈ A, z.1 ∈ T ∧ z.2 ∈ T
  ne : ∀ z ∈ A, z.1 ≠ z.2
  out : ∀ x, #(tails A x) ≤ d
  inn : ∀ x, #(heads A x) ≤ d

variable {A : Arrows V} {T S : Finset V} {d : ℕ}

lemma Plain.fair (h : Plain T d A) : Fair T (2*d) (net A) := by
  constructor
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact insert_subset (h.inside _ hz).1 (singleton_subset_iff.mpr (h.inside _ hz).2)
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact card_pair (h.ne _ hz)
  · intro x _
    have hs : atPoint (net A) x ⊆ net (tails A x ∪ heads A x) := by
      intro a ha
      obtain ⟨ha,hx⟩ := mem_atPoint.mp ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨z,?_,rfl⟩
      simp only [ends,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,rfl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,rfl⟩)
    rw [two_mul]
    exact (card_le_card hs).trans (card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add (h.out _) (h.inn _))))

lemma two_ends (z y : V × V) (he : ends y = ends z) : y=z ∨ y=z.swap := by
  rcases z with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp only [ends] at he
  have ha : a ∈ ({c,d} : Finset V) := by rw [he]; simp
  have hb : b ∈ ({c,d} : Finset V) := by rw [he]; simp
  have hc : c ∈ ({a,b} : Finset V) := by rw [← he]; simp
  have hd : d ∈ ({a,b} : Finset V) := by rw [← he]; simp
  simp only [mem_insert,mem_singleton] at *
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  grind

lemma run_net (A : Arrows V) (S : Finset V) :
    #(occupied A S) ≤ 2 * #(live (net A) S) := by
  refine card_le_mul_card_image_of_maps_to (f:=ends) ?_ _ ?_
  · intro z hz
    obtain ⟨ha,hx,hy⟩ := mem_filter.mp hz
    exact mem_live.mpr ⟨mem_image_of_mem _ ha,insert_subset hx (singleton_subset_iff.mpr hy)⟩
  · intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_live.mp ha).1
    refine le_trans (b:=#({z,z.swap} : Finset (V × V))) (card_le_card ?_) ?_
    · intro y hy
      exact mem_insert.mpr ((two_ends z y (mem_filter.mp hy).2).imp_right mem_singleton.mpr)
    · exact (card_insert_le _ _).trans (by simp)

def charge (D : Draw V) (A : Arrows V) := ∑ z ∈ A, D.p z.1 * D.p z.2

lemma Plain.mass (h : Plain T d A) (D : Draw V) : D.mass (net A) id ≤ charge D A := by
  unfold Draw.mass net charge
  apply (sum_image_le_of_nonneg fun _ _ => D.chance_pos _).trans
  apply sum_le_sum
  intro z hz
  simp [chance,ends,h.ne _ hz]

lemma sweep {G : Net V} (h : Fair T d G) (S : Finset V) :
    ∃ J ∈ lists G id, (∀ a ∈ J, a ⊆ S) ∧ #(live G S) ≤ #J * 2 * d := by
  obtain ⟨J,hj,hs,hmax⟩ := packing (S:=S) G
  let W := J.biUnion id
  have hi := ((mem_lists _ _).mp hj).1
  have ht : W ⊆ T := biUnion_subset.mpr fun a ha => h.inside a (hi ha)
  have hc : #W ≤ #J * 2 := card_biUnion_le_card_mul _ _ _
    fun a ha => (h.two a (hi ha)).le
  refine ⟨J,hj,hs,?_⟩
  have hh : live G S ⊆ W.biUnion (atPoint G) := by
    intro e he
    have hu : ¬Disjoint e W := by
      intro hd
      have hw : e ⊆ W := subset_biUnion_of_mem id (hmax _ he hd)
      have hz := disjoint_self.mp (Disjoint.mono_right hw hd)
      have h₂ := h.two _ (mem_live.mp he).1
      simp [hz] at h₂
    obtain ⟨x,hx,hw⟩ := not_disjoint_iff.mp hu
    exact mem_biUnion.mpr ⟨x,hw,mem_atPoint.mpr ⟨(mem_live.mp he).1,hx⟩⟩
  exact (card_le_card hh).trans ((card_biUnion_le_card_mul _ _ _
    fun x hx => h.sparse x (ht hx)).trans (Nat.mul_le_mul_right _ hc))

end Erdos749.Sound
