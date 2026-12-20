import Erdos749.PageLift
import Erdos749.Parabolas

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


variable [Fact p.Prime]

abbrev Pt (p : ℕ) := ZMod p × ZMod p
abbrev Box (p d : ℕ) := Fin d → Pt p

def arc (a : ZMod p) := univ.image fun x : ZMod p => (x,a*x^2)

def fan (S : Slopes p) := S.T.biUnion arc

lemma mem_arc {x : Pt p} {a : ZMod p} : x ∈ arc a ↔ x.2 = a*x.1^2 := by
  constructor
  · intro hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    rfl
  exact fun h => mem_image.mpr ⟨x.1,mem_univ _,Prod.ext rfl h.symm⟩

lemma mem_fan {x : Pt p} {S : Slopes p} : x ∈ fan S ↔ ∃ a ∈ S.T, x.2 = a*x.1^2 := by
  simp only [fan,mem_biUnion,mem_arc]

lemma fan_size (S : Slopes p) : (fan S).card ≤ 3*p := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ p (fun _ _ =>
    card_image_le.trans (card_univ.le.trans (ZMod.card _).le))).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ S.card

theorem fan_full (S : Slopes p) : Covers (fan S) (fan S) := by
  intro z
  obtain ⟨a,ha,b,hb,u,v,hx,hy⟩ := S.cover z.1 z.2
  exact ⟨(u,a*u^2),mem_fan.mpr ⟨_,ha,rfl⟩,(v,b*v^2),mem_fan.mpr ⟨_,hb,rfl⟩,
    Prod.ext hx hy⟩

lemma arc_bound {a b : ZMod p} (h : a+b ≠ 0) : Bound (arc a) (arc b) 2 := by
  intro z
  apply le_trans _ (two_roots h z.1 z.2)
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_meet.mp hx
    rw [mem_arc,Prod.fst_sub,Prod.snd_sub] at hb
    exact mem_filter.mpr ⟨mem_univ _,by rw [← mem_arc.mp ha,← hb,add_sub_cancel]⟩
  intro x hx y hy he
  exact Prod.ext he (by rw [mem_arc.mp (mem_meet.mp hx).1,
    mem_arc.mp (mem_meet.mp hy).1,he])

theorem fan_bound (S : Slopes p) : Bound (fan S) (fan S) 18 := by
  intro z
  let L := S.T ×ˢ S.T
  have hh : L.card ≤ 9 := by rw [show L = _ from rfl,card_product];exact Nat.mul_le_mul S.card S.card
  let F (u : Pt p) := Trellis.meet (arc u.1) (arc u.2) z
  have hl : ∀ u ∈ L, (F u).card ≤ 2 := fun _ h =>
    arc_bound (S.regular _ (mem_product.mp h).1 _ (mem_product.mp h).2) z
  apply le_trans _ ((card_biUnion_le (s:=L) (t:=F)).trans
    ((sum_le_card_nsmul _ _ 2 hl).trans (by rw [smul_eq_mul];omega)))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hy⟩ := mem_meet.mp hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨b,hb,hy⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_meet.mpr ⟨hx,hy⟩⟩

end Erdos749.Trident
