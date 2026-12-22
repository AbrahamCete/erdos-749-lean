import Erdos749.DuneStencil

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Dune
open Trellis Trident
open Beacon (wing wing_sub wings wing_size slice slice_sub slice_size code_size code_ship
  garage mass_bound factor Mark pencil)
open Function
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable [Fact p.Prime]

set_option synthInstance.maxSize 512
set_option exponentiation.threshold 11000


theorem draw (L : Site p) {s : Finset (House p)}
    (hf : Lines (ZMod p) s (fun x => (L.G x).1))
    (ht : fit p 2050 stage₂ s (fun x => (L.G x).1) L.base) :
    Lace s L.layer 6 (bill * rate p s) := by
  intro I inst A K ha t
  let H := (LinearMap.snd (ZMod p) (Tower p) (Box p 450)).comp L.G.toLinearMap
  let F (x : House p) := (L.G x).1
  let r := ((cones L.S 450).card / (Fintype.card (Box p 450) : ℝ))
  have hr : 0 ≤ r := by unfold r; positivity
  have hh (i : I) : Light (fun w : Toss p => (mixed (A i) (L.layer w) t : ℝ)) 6
      (hits (A i) (back F (L.G t).1) L.base * r) := by
    have hu : Lines (ZMod p) (A i) F :=
      fun x hx y hy z hz => hf _ (ha.inside i hx) _ (ha.inside i hy) _ (ha.inside i hz)
    have hl := line_light (F:=F) L.S H (fun x y he => L.G.injective he) hu L.base (L.G t)
    have he : (fun x => (F x,H x)) = (L.G : House p → House p) := by funext;rfl
    rw [he] at hl
    simp only [Site.layer,mixed_return]
    exact hl
  have hp := independent (fun i (w : Toss p) => (mixed (A i) (L.layer w) t : ℝ)) _ hh
  apply Loom.change_fintype
  apply hp.weaken (by norm_num)
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (ha.hit (back F (L.G t).1) L.base) hr).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (fitting (Fact.out (p:=p.Prime)).pos stage_two (weight_one _)
    (box_card _ _) (volume L.S 450) ht _).trans
  rw [show 2050+450=2500 by decide,bill,rate]
  exact le_of_eq (by ring)

theorem room (hp : 9 ≤ p) {A : Finset (Finset (House p))}
    (ha : A.card ≤ p^200) (hs : ∀ s ∈ A, s.card ≤ p^2501) :
    ∃ L : Site p, ∀ s ∈ A, Lace s L.layer 6 (bill * rate p s) := by
  let I := LinearMap.fst (ZMod p) (Tower p) (Box p 450)
  let J := (LinearMap.fst (ZMod p) (Hall p) (Box p 675)).comp I
  let L := (LinearMap.fst (ZMod p) (Box p 750) (Box p 625)).comp J
  have hI : Surjective I := fun x => ⟨(x,0),rfl⟩
  have hJ : Surjective J := fun x => ⟨((x,0),0),rfl⟩
  have hL : Surjective L := fun x => ⟨(((x,0),0),0),rfl⟩
  obtain ⟨G,hG⟩ := Trident.spread hp (ZMod.card p)
    L hL (box_card _ _) J hJ (hall_card p) I hI (tower_card p) A ha hs
  obtain ⟨S⟩ := Packets.Lift.slopes_exist (lt_of_lt_of_le (by decide : 7 < 9) hp)
  obtain ⟨f,hf⟩ := Trident.middle hp (weight_one 750) (weight_one 625)
    (box_card p 750) (box_card p 625) (volume S 625) A ha (F:=L ∘ G)
    (fun s h => first_fit (le_trans (by decide : 1 ≤ 9) hp)
      (box_card p 750) (weight_one _) (volume S 750) (hG s h).start)
    (fun s h => (hG s h).first) (by decide) (fun x => (G x).1.1.2)
  obtain ⟨g,hg⟩ := Trident.middle hp stage_one (weight_one 675)
    (n:=1375) (hall_card p) (box_card p 675) (volume S 675) A ha (F:=J ∘ G)
    (D:=attachRows (cones S 750) (cones S 625) f) hf
    (fun s h => (hG s h).second) (by decide) (fun x => (G x).1.2)
  exact ⟨⟨S,G,f,g⟩,fun s h => draw ⟨S,G,f,g⟩ (hG s h).endgame (hg s h)⟩

end Erdos749.Dune
