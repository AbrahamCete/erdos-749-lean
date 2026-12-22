import Erdos749.BeaconDart

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

set_option synthInstance.maxSize 512
set_option exponentiation.threshold 11000

lemma rows_sub {A B : Type} [AddCommGroup B] {D E : Finset A} {S T : Finset B}
    (h : D ⊆ E) (g : S ⊆ T) (w : A → B) : attachRows D S w ⊆ attachRows E T w :=
  map_subset_map.mpr (product_subset_product h g)

variable [Fact p.Prime] (L : Site p)

def wing (a : ZMod p) (e : Bool) (w : Toss p) := returnSet L.G
  (attachRows (attachRows (attachRows (flight a e 750) (flight a e 625) L.f)
    (flight a e 675) L.g) (flight a e 450) w)

lemma wing_size (a : ZMod p) (e : Bool) (w : Toss p) :
    (wing L a e w).card = (p/2)^2500 := by
  simp only [wing,card_returnSet,rows_card,flight_size,← pow_add]

lemma wing_sub {a : ZMod p} (ha : a ∈ L.S.T) (e : Bool) (w : Toss p) :
    wing L a e w ⊆ L.layer w :=
  map_subset_map.mpr (rows_sub (rows_sub (rows_sub (flight_cones ha e 750)
    (flight_cones ha e 625) L.f) (flight_cones ha e 675) L.g) (flight_cones ha e 450) w)

lemma wings {a : ZMod p} (ha : a ∈ L.S.T) (w v : Toss p) :
    Bound (wing L a false w) (wing L a true v) 1 := by
  have B := airborne (L.S.regular a ha a ha)
  exact Bound.transport L.G ((((B 750).rows (B 625) L.f L.f).rows
    (B 675) L.g L.g).rows (B 450) w v)

lemma pencil : ∃ a : ZMod p, a ∈ L.S.T := by
  obtain ⟨x,hx,_⟩ := L.S.cover 0 0
  exact ⟨x,hx⟩

end Erdos749.Beacon
