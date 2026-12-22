import Erdos749.NarrowsDouble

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

variable {D : Lane n}

lemma totals (h : a+b=m) {Z X Y X' Y' : Word m}
    (hu : Clean a Z X Y) (hv : Clean a Z X' Y') :
    (top a b X).val + (top a b Y).val =
      (top a b X').val + (top a b Y').val := by
  have hh : X.val+Y.val=X'.val+Y'.val := by
    rw [pass_formula, hu.sum, hu.full, pass_formula X' Y', hv.sum, hv.full]
  have hl : (bot a X).val+(bot a Y).val=(bot a X').val+(bot a Y').val := by
    rw [pass_formula,← bot_sum (by omega),hu.sum,hu.low,pass_formula (bot a X') (bot a Y'),
      ← bot_sum (by omega),hv.sum,hv.low]
  have key (x y : Word m) :
      x.val+y.val=(bot a x).val+(bot a y).val+4^a*((top a b x).val+(top a b y).val) := by
    have hx := join_val h (bot a x) (top a b x)
    have hy := join_val h (bot a y) (top a b y)
    rw [join_split h] at hx hy
    rw [mul_add]
    omega
  rw [key X Y,key X' Y',hl] at hh
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel hh)

lemma clean_transfer {Z X Y X' Y' : Word D.width}
    (hu : Clean D.a Z X Y) (hv : Clean D.a Z X' Y') (u v : Word D.gap) :
    pass (D.splice X u) (D.splice Y v) = pass (D.splice X' u) (D.splice Y' v) := by
  unfold Lane.splice
  rw [Page.pass_up (Nat.add_sub_of_le D.right),Page.pass_up (Nat.add_sub_of_le D.right),
    Page.pass_up D.gap_def,Page.pass_up D.gap_def,hu.low,hv.low]
  unfold relay
  rw [totals D.width_def hu hv]

def signal (D : Lane n) (z : Word n) := clean (bot D.a (bot D.b z))
def aim (D : Lane n) (z : Word n) := top D.a D.gap (bot D.b z) - (signal D z:Word D.gap)
def feed (D : Lane n) (z : Word n) (u v : Word D.gap) :=
  Splice.join D.width (bot D.a (bot D.b z))
    (top D.b (n-D.b) z - (relay (signal D z) u v : Word (n-D.b)) + (signal D z:Word (n-D.b)))

lemma feed_sum {z : Word n} {u v : Word D.gap} {X Y : Word D.width}
    (hu : u+v=aim D z) (hh : Clean D.a (feed D z u v) X Y) :
    D.splice X u + D.splice Y v = z := by
  have hl := hh.low
  rw [feed,bot_join D.width_def] at hl
  apply Page.splice_sum
  · rw [← bot_sum (by exact Nat.le_add_right .. : D.a ≤ D.width),
      hh.sum,feed,bot_join D.width_def]
  · rw [hl];exact hu
  rw [hl,hh.sum,feed,top_join D.width_def]
  rfl

lemma physical (D : Lane n) (z : Word n) (u v : Word D.gap) (ha : 0 < D.a) :
    ∃ k, ∀ X Y : Word D.width, Clean D.a (feed D z u v) X Y →
      pass (D.splice X u) (D.splice Y v) = k := by
  obtain ⟨X,Y,h⟩ := clean_exists ha (Nat.le_add_right ..) (feed D z u v)
  exact ⟨_,fun _ _ h' => clean_transfer (D:=D) h' h u v⟩

end Erdos749.Narrows
