import Erdos749.ShoalBranch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Page (Covers flex clean lift)

def display (n : ℕ) : Stripe := fun i => (guide n i).biUnion id

lemma covers_display (h : Mature n) (hi : i ∈ inside n) :
    Covers (display n i) (display n i) := by
  intro z
  rw [display,guide_eq h hi]
  obtain ⟨U,hU,V,hV,x,hx,y,hy,he⟩ := (shelf i (opened h hi)).basis
    (tone n) z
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

lemma dressed (h : Mature n) (S : Mark n → Finset (Word (lane n).width))
    (hc : ∀ i j, Covers (S i) (S j)) (z : Word n) :
    ∃ i j : Mark n, ∃ x ∈ (lane n).deck (flex (lane n).a (S i)) (sheet n i),
      ∃ y ∈ (lane n).deck (flex (lane n).a (S j)) (sheet n j), x+y=z := by
  let D := lane n
  obtain ⟨i,j,u,hu,v,hv,he⟩ := basis h (top D.a D.gap (bot D.b z) -
    (clean (bot D.a (bot D.b z)) : Word D.gap))
  change Word D.gap at u v
  have ha : 0 < D.a := by rw [show D.a = _ from h.low]; unfold pitch; positivity
  obtain ⟨x,hx,y,hy,hh⟩ := lift (D:=D) ha (hc i j) he
  exact ⟨i,j,_,D.mem_deck.mpr (by rw [D.splice_front,D.splice_body];exact ⟨hx,hu⟩),
    _,D.mem_deck.mpr (by rw [D.splice_front,D.splice_body];exact ⟨hy,hv⟩),hh⟩

end Erdos749.Shoal
