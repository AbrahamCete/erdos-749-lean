import Erdos749.NarrowsStitch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Page (Covers flex moves half clean relay pass_formula join_val)

def outfit (n : ℕ) (S : Finset (Face n)) :=
  flex (inner n).width (flex (lo n) S)

lemma fulfil (hn : Mature n) (S : Mark n → Finset (Face n))
    (hc : ∀ i j, Covers (S i) (S j)) {z : Word n}
    {X X' : First n} {Y Y' : Second n} {i j : Mark n}
    (hi : Listed i X Y) (hj : Listed j X' Y')
    (hxx : X+X'=Estuary.request₁ z) (hyy : Y+Y'=Estuary.request₂ z X X') :
    ∃ x ∈ launch (n:=n) (outfit n ∘ S) i, ∃ y ∈ launch (n:=n) (outfit n ∘ S) j, x+y=z := by
  let D := inner n
  let W := bot (edge n) z
  let T := bot (tip n) W
  have ha := hn.tip_end.trans hn.cove_edge
  have hb : (inner n).width ≤ (desk n).width :=
    hn.bend.le.trans (Nat.le_add_right ..)
  let A := feed D T X X'
  let k := Estuary.handPass z X X'
  have hk := (physical D T X X' (Mature.lo_pos (n:=n))).choose_spec
  change X+X'=aim D T at hxx
  change Y+Y'=top (tip n) (edge n-tip n) W - (k:Second n) at hyy
  let R : Word (n-edge n) :=
    top (edge n) (n-edge n) z - (relay k Y Y' : Word (n-edge n)) + (clean A : Word (n-edge n))
  obtain ⟨p,hp,q,hq,hs,hh⟩ := double (Mature.lo_pos (n:=n))
    (show lo n ≤ (inner n).width from Nat.le_add_right ..) hb (hc i j)
    (Splice.join (desk n).width A R)
  rw [bot_join hn.split] at hh
  have hl : headWord n p X + headWord n q X' = T :=
    feed_sum (D:=D) (z:=T) hxx hh
  have hf : pass (headWord n p X) (headWord n q X') = k := hk _ _ hh
  refine ⟨stitch n p X Y,stitch_good hn hi hp,
    stitch n q X' Y',stitch_good hn hj hq,?_⟩
  apply join_sum (Nat.add_sub_of_le (edge_le n))
  · apply join_sum (Nat.add_sub_of_le ha)
    · exact hl
    rw [hf]
    exact hyy
  rw [trunk,trunk,Page.pass_up (Nat.add_sub_of_le ha),hf]
  have hw := top_sum hn.split.le p q
  rw [hs,top_join hn.split,hh.full] at hw
  change _ - _ + (clean A : Word (n-edge n)) =
    rightArm n p + rightArm n q + (clean A : Word (n-edge n)) at hw
  exact (add_right_cancel hw).symm

/-- Choose the two complete body words first. The nested carry corrections
make their targets independent of the two marks that solve them. -/
theorem store_complete (hn : Mature n) (S : Mark n → Finset (Face n))
    (hc : ∀ i j, Covers (S i) (S j)) :
    Covers (store (n:=n) (outfit n ∘ S)) (store (n:=n) (outfit n ∘ S)) := by
  intro z
  obtain ⟨X,X',hx,hx',hxx⟩ := attend_cover hn (blank n) (blank n) (Segment.initial hn)
    (Estuary.request₁ z)
  obtain ⟨Y,Y',i,j,hi,hj,hyy⟩ := duo hn hx hx' (Estuary.request₂ z X X')
  obtain ⟨x,hu,y,hv,he⟩ := fulfil hn S hc hi hj hxx hyy
  exact ⟨x,store_mem.mpr ⟨i,hu⟩,y,store_mem.mpr ⟨j,hv⟩,he⟩

end Erdos749.Narrows
