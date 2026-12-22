import Erdos749.NarrowsFleetDesk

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

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ uₙ : Mark n} {jₗ vₗ : Mark l} {Y Z : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)

lemma limit_one (h : ∀ y ∈ Y, y < 4^n) : Limit n 1 Y := by
  intro Z hz hf
  apply card_le_one.mpr
  intro x hx y hy
  have he := congrArg ZMod.val (show (x:Word n) = (y:Word n) from hf x hx y hy)
  rwa [ZMod.val_natCast_of_lt (h x (hz hx)),ZMod.val_natCast_of_lt (h y (hz hy))] at he

lemma together (hn : Mature n) (hb : Limit n K Y)
    (hy : ∀ y ∈ Y, (y:Word n) ∈ launch P iₙ)
    (hx : ∀ y ∈ Y, V-y ∈ launch P uₙ)
    (hc : Bound (P iₙ) (P uₙ) C) :
    Y.card ≤ 16*(C*(purse n*K)) := by
  rw [← receipts]
  let D (p : Receipt) := Y.filter fun y : ℕ =>
    face n y + face n (V-y).val = settle n (face n V.val) p
  apply by_bound Y _ _ D
  · intro y h
    obtain ⟨p,hp⟩ := face_sum hn (sum_val V y)
    exact ⟨p,mem_univ _,mem_filter.mpr ⟨h,(add_comm _ _).trans hp⟩⟩
  intro p _
  apply le_trans _ (Nat.mul_le_mul_right _ (hc (settle n (face n V.val) p)))
  apply count_rows (D p) (face n)
  · intro y hh
    obtain ⟨h,he⟩ := mem_filter.mp hh
    exact meet_plus (face_mem hn (hy _ h)) (launch_mem.mp (hx _ h)).1 he
  intro w _
  let Z := cell (D p) (face n) w
  have hs : Z ⊆ Y := fun _ h => (mem_filter.mp (mem_cell.mp h).1).1
  have hf : Same Z (face n) := fun _ h _ g => (mem_cell.mp h).2.trans (mem_cell.mp g).2.symm
  have hsh : Short n n := ⟨le_rfl,by omega⟩
  exact (near_compare hn hn hsh (V:=V)
    (fun _ h => (launch_mem.mp (hx _ (hs h))).2) (fun _ h => middle hn (hy _ (hs h)))
    hf hf (hb.mono hs)).trans (Nat.mul_le_mul_right _ (clash_small ..))

lemma launch_cap (hn : Mature n) (hc : Bound (P iₙ) (P uₙ) C) :
    Bound (launch P iₙ) (launch P uₙ) (16*(C*purse n)) := by
  intro z
  let S := Trellis.meet (launch P iₙ) (launch P uₙ) z
  let Y := S.image ZMod.val
  have hb : Limit n 1 Y := by
    apply limit_one
    intro _ h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact x.val_lt
  have hh (y) (hy : y ∈ Y) : (y:Word n) ∈ launch P iₙ ∧ z-y ∈ launch P uₙ := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [ZMod.natCast_zmod_val]
    exact mem_meet.mp hx
  have hu := together hn hb (fun _ h => (hh _ h).1) (fun _ h => (hh _ h).2) hc
  rw [mul_one] at hu
  exact (card_image_of_injective S (by exact ZMod.val_injective _)).symm.le.trans hu

def coverCap (C n : ℕ) := 2*copies n*(2*copies n*(16*(C*purse n)))

lemma store_bound (h : Mature n) (hc : ∀ i j, Bound (P i) (P j) C) :
    Bound (store P) (store P) (coverCap C n) :=
  mixed_self _ (fun i j => launch_cap h (hc i j))

end Erdos749.Narrows
