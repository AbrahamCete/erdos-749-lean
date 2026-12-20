import Erdos749.TridentHouse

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

set_option synthInstance.maxSize 512
set_option exponentiation.threshold 11000

theorem prepare (hp : 9 ≤ p) {A : Finset (Finset (House p))}
    (ha : A.card ≤ p^200) (hs : ∀ s ∈ A, s.card ≤ p^2501) :
    ∃ L : Site p, ∀ s ∈ A, L.Good s := by
  let I := LinearMap.fst (ZMod p) (Tower p) (Box p 450)
  let J := (LinearMap.fst (ZMod p) (Hall p) (Box p 675)).comp I
  let L := (LinearMap.fst (ZMod p) (Box p 750) (Box p 625)).comp J
  have hI : Surjective I := fun x => ⟨(x,0),rfl⟩
  have hJ : Surjective J := fun x => ⟨((x,0),0),rfl⟩
  have hL : Surjective L := fun x => ⟨(((x,0),0),0),rfl⟩
  obtain ⟨G,hG⟩ := Trident.spread hp (ZMod.card p)
    L hL (box_card _ _) J hJ (hall_card p) I hI (tower_card p) A ha hs
  obtain ⟨S⟩ := slopes_exist (lt_of_lt_of_le (by decide : 7 < 9) hp)
  obtain ⟨f,hf⟩ := Trident.middle hp (weight_one 750) (weight_one 625)
    (box_card p 750) (box_card p 625) (volume S 625) A ha (F:=L ∘ G)
    (fun s h => first_fit (le_trans (by decide : 1 ≤ 9) hp)
      (box_card p 750) (weight_one _) (volume S 750) (hG s h).start)
    (fun s h => (hG s h).first) (by decide) (fun x => (G x).1.1.2)
  obtain ⟨g,hg⟩ := Trident.middle hp stage_one (weight_one 675)
    (n:=1375) (hall_card p) (box_card p 675) (volume S 675) A ha (F:=J ∘ G)
    (D:=attachRows (cones S 750) (cones S 625) f) hf
    (fun s h => (hG s h).second) (by decide) (fun x => (G x).1.2)
  exact ⟨⟨S,G,f,g⟩,fun s h => Site.light _ (hG s h).endgame (hg s h)⟩

end Erdos749.Trident
