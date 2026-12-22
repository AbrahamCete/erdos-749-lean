import Erdos749.DuneRoute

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

open Canyon (encode encode_split high low low_encode high_encode)
variable [NeZero N] [NeZero R]

/-- Words written low-to-high and high-to-low. The conditional digits
need not be translates of one alphabet. -/
def up (X : Finset (ZMod N)) (Y : ZMod N → Finset (ZMod R)) :=
  X.biUnion fun x => (Y x).image fun y => encode (x,y)

def down (F : ZMod R → Finset (ZMod N)) (D : Finset (ZMod R)) :=
  D.biUnion fun y => (F y).image fun x => encode (x,y)

variable {X : Finset (ZMod N)} {Y : ZMod N → Finset (ZMod R)}
  {F : ZMod R → Finset (ZMod N)} {D : Finset (ZMod R)} {z : ZMod (N*R)}

lemma mem_up : z ∈ up X Y ↔ low N R z ∈ X ∧ Canyon.high N R z ∈ Y (low N R z) := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    simpa using And.intro hx hy
  exact fun h => mem_biUnion.mpr ⟨_,h.1,mem_image.mpr ⟨_,h.2,encode_split z⟩⟩

lemma mem_down : z ∈ down F D ↔ Canyon.high N R z ∈ D ∧ low N R z ∈ F (Canyon.high N R z) := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    simpa using And.intro hy hx
  exact fun h => mem_biUnion.mpr ⟨_,h.1,mem_image.mpr ⟨_,h.2,encode_split z⟩⟩

lemma separate {x y : ZMod (N*R)} (hl : low N R x = low N R y) (hh : Canyon.high N R x = Canyon.high N R y) :
    x = y := by rw [← encode_split x,← encode_split y,hl,hh]

lemma carry {x y : ZMod (N*R)} (h : x+y = z) :
    Canyon.high N R x + Canyon.high N R y = Canyon.high N R z ∨ Canyon.high N R x + Canyon.high N R y = Canyon.high N R z-1 := by
  subst z
  obtain ⟨b,hb⟩ := word_wrap x y
  have he := congrArg (· / N) hb
  rw [show b.toNat*(N*R)=N*(b.toNat*R) by ring,Nat.add_mul_div_left _ _ (NeZero.pos N),
    Nat.add_div (NeZero.pos N)] at he
  have hc := congrArg (Nat.cast (R:=ZMod R)) he
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] at hc
  unfold Canyon.high
  split_ifs at hc <;> simp only [Nat.cast_one,Nat.cast_zero,add_zero] at hc
  · exact Or.inr (eq_sub_of_add_eq hc)
  · exact Or.inl hc

lemma cut {x y : ZMod (N*R)} (h : x+y = z) : low N R x + low N R y = low N R z := by
  rw [← h,Canyon.bottom,Canyon.bottom,Canyon.bottom,map_add]

end Erdos749.Dune
