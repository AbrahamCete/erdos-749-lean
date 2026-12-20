import Erdos749.PageRibbon

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Page
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


def Covers {G : Type} [Add G] (S T : Finset G) :=
  ∀ z : G, ∃ x ∈ S, ∃ y ∈ T, x+y=z

lemma covers_tensor (h : a+b=m) {S T : Finset (Word a)} {U V : Finset (Word b)}
    (hl : Covers S T) (hu : Covers U V) :
    Covers (tensor m S U) (tensor m T V) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := hl (bot a z)
  obtain ⟨u,hu,v,hv,hf⟩ := hu (top a b z - (pass x y : Word b))
  refine ⟨join m x u,mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩,
    join m y v,mem_image.mpr ⟨(y,v),mem_product.mpr ⟨hy,hv⟩,rfl⟩,?_⟩
  apply word_ext h
  · rw [bot_sum (by omega),bot_join h,bot_join h,he]
  rw [top_sum h.le,bot_join h,bot_join h,top_join h,top_join h,hf,sub_add_cancel]

lemma covers_walls (S : Stripe) (h : i ≤ j) (hf : ∀ k ∈ Ico i j, Covers (S k) (S k)) :
    Covers (panel S (wall i) (wall j)) (panel S (wall i) (wall j)) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [blank _ rfl]
    exact fun z => ⟨0,mem_univ _,z,mem_univ _,zero_add _⟩
  | succ j h ih =>
    have hl := wall_mono.monotone h
    have hu := wall_mono.monotone (Nat.le_succ j)
    rw [Timber.split _ (wall_edge i) (wall_edge j) hl hu,one_wall S j]
    apply covers_tensor (by omega)
    · apply ih
      intro k hk
      exact hf k (mem_Ico.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.trans (Nat.lt_succ_self _)⟩)
    exact hf j (mem_Ico.mpr ⟨h,Nat.lt_succ_self _⟩)

def display (n : ℕ) : Stripe := fun i => (guide n i).biUnion id

lemma covers_display (h : Mature n) (hi : i ∈ inside n) :
    Covers (display n i) (display n i) := by
  intro z
  rw [display,guide_eq h hi]
  obtain ⟨U,hU,V,hV,x,hx,y,hy,he⟩ := (shelf i (opened h hi)).basis
    ⟨book.tag n i,label_lt h hi⟩ z
  exact ⟨x,mem_biUnion.mpr ⟨U,hU,hx⟩,y,mem_biUnion.mpr ⟨V,hV,hy⟩,he⟩

lemma covers_body (h : Mature n) :
    let S := panel (display n) (lane n).a (lane n).b
    Covers S S := by
  have hh := covers_walls (display n) (slot_mono (lane n).left)
    (fun _ hi => covers_display h hi)
  rwa [show wall (slot (lane n).a)=(lane n).a from low_edge n,
    show wall (slot (lane n).b)=(lane n).b from high_edge n] at hh

lemma select {x : Word (lane n).gap}
    (hx : x ∈ panel (display n) (lane n).a (lane n).b) : ∃ u : Mark n, x ∈ sheet n u := by
  have hx' := (mem_filter.mp hx).2
  have hh (i : ℕ) : ∃ U ∈ guide n i, i ∈ inside n →
      Splice.cut (wall i) (wall (i+1)) (4^(lane n).a*x.val) ∈ U := by
    by_cases hi : i ∈ inside n
    · obtain ⟨U,hU,hu⟩ := mem_biUnion.mp (hx' i hi)
      exact ⟨U,hU,fun _ => hu⟩
    obtain ⟨U,hU⟩ := guide_exists n i
    exact ⟨U,hU,fun h => (hi h).elim⟩
  choose S hs hu using hh
  obtain ⟨u,he⟩ := ribbon_exists S (fun i _ => hs i)
  exact ⟨u,mem_filter.mpr ⟨mem_univ _,fun i hi => (he i hi).symm ▸ hu i hi⟩⟩

theorem basis (h : Mature n) (z : Word (lane n).gap) :
    ∃ u v : Mark n, ∃ x ∈ sheet n u, ∃ y ∈ sheet n v, x+y=z := by
  obtain ⟨x,hx,y,hy,he⟩ := covers_body h z
  obtain ⟨u,hu⟩ := select hx
  obtain ⟨v,hv⟩ := select hy
  exact ⟨u,v,x,hu,y,hv,he⟩

end Erdos749.Page
