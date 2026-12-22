import Erdos749.ReefWeather
import Erdos749.TridentSupply

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-! Each used pencil has two disjoint ranges of first coordinates.  Separate them
in *every* coordinate, not just once, to rule out independent partial swaps. -/

variable [Fact p.Prime]

def jet (a : ZMod p) (e : Bool) (x : ℕ) : Pt p :=
  let v : ZMod p := ↑(x + e.toNat*(p/2))
  (v, a*v^2)

def dart (a : ZMod p) (e : Bool) := (range (p/2)).image (jet a e)

lemma jet_val (a : ZMod p) (e : Bool) {x : ℕ} (h : x ∈ range (p/2)) :
    (jet a e x).1.val = x + e.toNat*(p/2) := by
  apply ZMod.val_natCast_of_lt
  rw [mem_range] at h
  cases e <;> simp <;> omega

lemma dart_size (a : ZMod p) (e : Bool) : (dart a e).card = p/2 := by
  rw [dart,card_image_of_injOn,card_range]
  intro x hx y hy he
  have hh := congrArg (fun u : Pt p => u.1.val) he
  rw [jet_val a e hx,jet_val a e hy] at hh
  exact Nat.add_right_cancel hh

lemma dart_fan {a : ZMod p} {S : Slopes p} (ha : a ∈ S.T) (e : Bool) :
    dart a e ⊆ fan S := by
  intro x hx
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  exact mem_fan.mpr ⟨a,ha,rfl⟩

lemma dart_arc {a : ZMod p} {e : Bool} {z : Pt p} (hz : z ∈ dart a e) :
    z.2 = a*z.1^2 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  rfl

lemma apart {a : ZMod p} {x y : Pt p}
    (hx : x ∈ dart a false) (hy : y ∈ dart a true) : x.1 ≠ y.1 := by
  obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy₁,rfl⟩ := mem_image.mp hy
  intro he
  have hh := congrArg ZMod.val he
  rw [jet_val a false hx₁,jet_val a true hy₁] at hh
  simp only [Bool.toNat_false,Bool.toNat_true,zero_mul,one_mul] at hh
  rw [mem_range] at hx₁
  omega

lemma darts {a : ZMod p} (ha : a+a ≠ 0) : Bound (dart a false) (dart a true) 1 := by
  intro z
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_meet.mp hx
  obtain ⟨hy,hy'⟩ := mem_meet.mp hy
  have h := dart_arc hx'
  have k := dart_arc hy'
  rw [Prod.snd_sub,Prod.fst_sub,dart_arc hx] at h
  rw [Prod.snd_sub,Prod.fst_sub,dart_arc hy] at k
  have he : (a+a)*(x.1 - (z.1-y.1))*(x.1-y.1) = 0 := by linear_combination k-h
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero ha (sub_ne_zero.mpr (apart hx hy'))))
  exact Prod.ext hh (by rw [dart_arc hx,dart_arc hy,hh])

def flight (a : ZMod p) (e : Bool) (d : ℕ) : Finset (Box p d) :=
  Fintype.piFinset (fun _ : Fin d => dart a e)

lemma flight_size (a : ZMod p) (e : Bool) (d : ℕ) :
    (flight a e d).card = (p/2)^d := by simp [flight,Fintype.card_piFinset,dart_size]

lemma flight_cones {a : ZMod p} {S : Slopes p} (ha : a ∈ S.T) (e : Bool) (d : ℕ) :
    flight a e d ⊆ cones S d := fun _ h => Fintype.mem_piFinset.mpr fun i =>
  dart_fan ha e (Fintype.mem_piFinset.mp h i)

lemma airborne {a : ZMod p} (ha : a+a ≠ 0) (d : ℕ) :
    Bound (flight a false d) (flight a true d) 1 := by
  intro z
  apply card_le_one.mpr
  have hh (x : Box p d) (hx : x ∈ Trellis.meet (flight a false d) (flight a true d) z)
      (i : Fin d) : x i ∈ Trellis.meet (dart a false) (dart a true) (z i) := by
    obtain ⟨hx,hy⟩ := mem_meet.mp hx
    exact mem_meet.mpr ⟨Fintype.mem_piFinset.mp hx i,Fintype.mem_piFinset.mp hy i⟩
  exact fun x hx y hy => funext fun i => card_le_one.mp (darts ha (z i)) _ (hh x hx i) _ (hh y hy i)

end Erdos749.Beacon
