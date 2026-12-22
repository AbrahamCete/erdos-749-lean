import Erdos749.NarrowsDuo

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

def leftArm (n : ℕ) (X : Face n) := bot (inner n).width X
def rightArm (n : ℕ) (X : Face n) := top (inner n).width (n-edge n) X

lemma Mature.split (h : Mature n) : (inner n).width + (n-edge n) = (desk n).width := by
  rw [h.bend]
  rfl

lemma face_unfold (h : Mature n) (x : ℕ) :
    face n x = Splice.join (desk n).width ((inner n).front x) (Splice.cut (edge n) n x) := by
  unfold face hand Lane.front
  change Splice.join (desk n).width _ _ = Splice.join (desk n).width
    (Splice.join (inner n).width (x:Word (lo n)) (Splice.cut (place n) (tip n) x)) _
  rw [h.bend]

def headWord (n : ℕ) (X : Face n) (a : First n) := (inner n).splice (leftArm n X) a
def trunk (n : ℕ) (X : Face n) (a : First n) (b : Second n) :=
  Splice.join (edge n) (headWord n X a) b
def stitch (n : ℕ) (X : Face n) (a : First n) (b : Second n) :=
  Splice.join n (trunk n X a b) (rightArm n X)

variable {X : Face n} {U₁ : First n} {U₂ : Second n}

lemma stitch_bot (hn : Mature n) (X : Face n) (U₁ : First n) (U₂ : Second n) :
    bot (tip n) (stitch n X U₁ U₂) = headWord n X U₁ := by
  have he := hn.tip_end.trans hn.cove_edge
  rw [← bot_bot he (edge_le n),stitch,bot_join (Nat.add_sub_of_le (edge_le n)),trunk,
    bot_join (Nat.add_sub_of_le he)]

lemma stitch_first (hn : Mature n) (X : Face n) (U₁ : First n) (U₂ : Second n) :
    Splice.cut (lo n) (place n) (stitch n X U₁ U₂).val = U₁ := by
  have hh : ((stitch n X U₁ U₂).val:Word (tip n)) = ((headWord n X U₁).val:Word (tip n)) :=
    (stitch_bot hn X U₁ U₂).trans (ZMod.natCast_zmod_val _).symm
  rw [prefix_cut (place_tip n) hh]
  exact (inner n).splice_body _ _

lemma stitch_second (hn : Mature n) (X : Face n) (U₁ : First n) (U₂ : Second n) :
    Splice.cut (tip n) (edge n) (stitch n X U₁ U₂).val = U₂ := by
  have h := edge_le n
  have hh : ((stitch n X U₁ U₂).val:Word (edge n)) = ((trunk n X U₁ U₂).val:Word (edge n)) :=
    (bot_join (Nat.add_sub_of_le h) (trunk n X U₁ U₂) (rightArm n X)).trans
      (ZMod.natCast_zmod_val _).symm
  rw [prefix_cut le_rfl hh]
  exact top_join (Nat.add_sub_of_le (hn.tip_end.trans hn.cove_edge)) _ _

lemma stitch_face (hn : Mature n) (X : Face n) (U₁ : First n) (U₂ : Second n) :
    face n (stitch n X U₁ U₂).val = X := by
  have hh : ((stitch n X U₁ U₂).val:Word (tip n)) = ((headWord n X U₁).val:Word (tip n)) :=
    (stitch_bot hn X U₁ U₂).trans (ZMod.natCast_zmod_val _).symm
  have hu : Splice.cut (edge n) n (stitch n X U₁ U₂).val = rightArm n X :=
    top_join (Nat.add_sub_of_le (edge_le n)) _ _
  have hf : (inner n).front (headWord n X U₁).val = leftArm n X :=
    (inner n).splice_front (leftArm n X) U₁
  rw [face_unfold hn, (inner n).front_eq hh,hf,hu,
    leftArm,rightArm,join_split hn.split]

lemma stitch_good (hn : Mature n) (hu : Listed uₙ U₁ U₂) (hx : X ∈ P uₙ) :
    stitch n X U₁ U₂ ∈ launch P uₙ :=
  launch_mem.mpr ⟨by rw [stitch_face hn];exact hx,
    hu _ (stitch_first hn ..) (stitch_second hn ..)⟩

end Erdos749.Narrows
