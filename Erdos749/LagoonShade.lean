import Erdos749.CoralPlate
import Erdos749.CoralCrownCover
import Erdos749.DuneTransfer

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

lemma two_ports {G : Type} [AddCommGroup G] {X : Finset G}
    (hX : Bound X X 2) :
    ∃ U V : Finset G, U ⊆ X ∧ V ⊆ X ∧ X.card / 2 ≤ U.card ∧ X.card / 2 ≤ V.card ∧
      Bound U V 1 := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show X.card / 2 ≤ X.card by omega)
  refine ⟨U, X \ U, hu, sdiff_subset, hc.ge, by rw [card_sdiff_of_subset hu]; omega, ?_⟩
  intro t
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_meet.mp hx
  obtain ⟨hy,hy'⟩ := mem_meet.mp hy
  obtain ⟨htx,hn⟩ := mem_sdiff.mp hx'
  obtain ⟨hty,-⟩ := mem_sdiff.mp hy'
  by_contra he
  have H : ({t-x,x,y} : Finset G) ⊆ meet X X t := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_meet.mpr ⟨htx, by simpa using hu hx⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_meet.mpr ⟨hu hx,htx⟩
    rw [mem_singleton.mp hz]
    exact mem_meet.mpr ⟨hu hy,hty⟩
  have hx0 : t-x ∉ ({x,y} : Finset G) := by
    intro h
    apply hn
    rcases mem_insert.mp h with h|h
    · rwa [h]
    · rwa [mem_singleton.mp h]
  have h3 := (card_le_card H).trans (hX t)
  rw [card_insert_of_notMem hx0,card_pair he] at h3
  omega

variable [NeZero R]

def east (x : ZMod R) := decide (R ≤ 2*x.val)

lemma east_pair {x y : ZMod R} (h : east x = east y) :
    2*x.val < 2*y.val + R := by
  have := x.val_lt
  simp only [east,decide_eq_decide] at h
  omega

lemma east_carry {X : Finset (Room R)} {a : Bool}
    (h : ∀ x ∈ X, east x.1 = a) {w v x y : Room R}
    (hw : w ∈ X) (hv : v ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (he : flat w + flat v = flat x + flat y) :
    w + v = x + y := by
  have hwx := east_pair ((h _ hw).trans (h _ hx).symm)
  have hvy := east_pair ((h _ hv).trans (h _ hy).symm)
  have hxw := east_pair ((h _ hx).trans (h _ hw).symm)
  have hyv := east_pair ((h _ hy).trans (h _ hv).symm)
  simp only [flat,← Nat.cast_add] at he
  have hh := (ZMod.natCast_eq_natCast_iff ..).mp he
  have h' := hh.of_dvd (dvd_mul_right R R)
  have A : w.1.val + v.1.val ≡ x.1.val + y.1.val [MOD R] := by
    simpa only [Nat.ModEq,Nat.add_mod (w.1.val + R * _),Nat.add_mod (x.1.val + R * _),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w.1.val_lt,Nat.mod_eq_of_lt v.1.val_lt,
      Nat.mod_eq_of_lt x.1.val_lt,Nat.mod_eq_of_lt y.1.val_lt] using h'
  have eq : w.1.val + v.1.val = x.1.val + y.1.val := by
    unfold Nat.ModEq at A
    have H := Nat.mod_add_div (w.1.val+v.1.val) R
    have K := Nat.mod_add_div (x.1.val+y.1.val) R
    rcases lt_trichotomy ((w.1.val+v.1.val)/R) ((x.1.val+y.1.val)/R) with l|l|l
    · have := Nat.mul_le_mul_left R l
      rw [Nat.mul_succ] at this
      omega
    · rw [l] at H; omega
    · have := Nat.mul_le_mul_left R l
      rw [Nat.mul_succ] at this
      omega
  apply flat_inj
  have H (x y : Room R) : flat x + flat y =
      flat (x+y) + (↑(R*((x.1.val+y.1.val)/R)) : ZMod (R*R)) := by
    have P := Nat.mod_add_div (x.1.val+y.1.val) R
    have Q : ((↑(R*(x.2.val+y.2.val)) : ZMod (R*R))) = ↑(R*(x.2+y.2).val) := by
      rw [ZMod.val_add]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq _ _).symm.mul_left' _)
    rw [flat,flat,flat,Prod.fst_add,Prod.snd_add,← Nat.cast_add,← Nat.cast_add]
    rw [show (x.1.val+R*x.2.val)+(y.1.val+R*y.2.val) =
      (x.1+y.1).val + R*(x.2.val+y.2.val) + R*((x.1.val+y.1.val)/R) by
        rw [ZMod.val_add]; linear_combination -P]
    simp only [Nat.cast_add,Q]
  simp only [Nat.cast_add] at he
  apply add_right_cancel (c := flat (x+y)) (a := flat (w+v))
    (b := (↑(R*((x.1.val+y.1.val)/R)) : ZMod (R*R)))
  rw [← eq,← H,eq,← H]
  simpa only [flat,Nat.cast_add] using he

end Erdos749.Lagoon
