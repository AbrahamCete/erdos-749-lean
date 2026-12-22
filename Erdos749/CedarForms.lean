import Erdos749.CedarRange

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! Compare two arbitrary partitions over a common ground label.
The upper partition need not refine, or even respect, the lower one. -/

variable {F G : Finset (Form p)} {A B : Tape p → Tape p}

abbrev Domain (p : ℕ) [Fact p.Prime] (l u : Leaf) := {x : Tape p // Quiet l u x}

def axis (F : Finset (Form p)) (l u : Leaf) (i : F) (x : Domain p l u) := i.val x.val

def signal (A B : Tape p → Tape p) (α β : ZMod p) (t x : Tape p) :=
  α • A x + β • B (t-x)

structure Joint (q : Rod) (l u : Leaf) (A B : Tape p → Tape p)
    (F G : Finset (Form p)) : Prop where
  shape : First l u
  low : Sheet q l A F
  high : Sheet q u B G

namespace Joint

variable (hj : Joint q l u A B F G)

include hj in
lemma incline (g) (hg : g ∈ G) :
    (fun x : Domain p l u => g x.val) ∈ linear (axis F l u) := by
  apply (hj.high.exchange (fun x : Domain p l u => x.val) _).mp _ g hg
  apply Across.extend _ hj.shape hj.low.div (fun x => x.property)
  exact (hj.low.exchange ..).mpr (fun f hf => var_mem (axis F l u) ⟨f,hf⟩)

include hj in
lemma square (f) (hf : f ∈ F) :
    (fun x : Domain p l u => f (B x.val)) ∈ linear (axis F l u) ^ 2 := by
  apply (hj.low.exchange (fun x : Domain p l u => B x.val) _).mp _ f hf
  apply Across.shrink _ hj.shape
  apply (hj.high.exchange ..).mpr
  intro g hg
  have hh := hj.incline g hg
  simp_rw [hj.high.square g hg,pow_two]
  exact Submodule.mul_mem_mul hh hh

include hj in
lemma drift (t : Tape p) (f) (hf : f ∈ F) :
    (fun x : Domain p l u => f (B (t-x.val)) - f (B x.val)) ∈ flat (axis F l u) := by
  simp_rw [← hj.low.sub f hf]
  apply (hj.low.exchange (fun x : Domain p l u => B (t-x.val) - B x.val) _).mp _ f hf
  apply Across.shrink _ hj.shape
  apply (hj.high.exchange ..).mpr
  intro g hg
  have hh := hj.incline g hg
  have hw : (fun x : Domain p l u => g x.val) ∈ flat (axis F l u) :=
    (show linear _ ≤ flat _ from le_sup_right) hh
  have he : (fun x : Domain p l u => g (B (t-x.val) - B x.val)) =
      (fun _ => (g t)^2) - (2*g t) • (fun x : Domain p l u => g x.val) := by
    funext x
    simp only [hj.high.sub g hg,hj.high.square g hg,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (flat (axis F l u)).sub_mem (constant_flat _ _) ((flat _).smul_mem (2*g t) hw)

end Joint

def slope (α β : ZMod p) : Sky p := prime p β / prime p α

def field (B : Tape p → Tape p) (F J : Finset (Form p)) (l u : Leaf)
    (i : F) : Domain p l u → Sky p := if i.val ∈ J then fun x => i.val (B x.val) else 0

def Mode (F J : Finset (Form p)) (W : Finset (Tape p)) (Q : Tape p → Tape p) :=
  ∀ f ∈ F, (f ∈ J → Fixed W (f ∘ Q)) ∧ (f ∉ J → Fixed W f)

lemma Joint.field (hj : Joint q l u A B F G) (J : Finset (Form p)) (i : F) :
    Cedar.field B F J l u i ∈ linear (axis F l u) ^ 2 := by
  by_cases he : i.val ∈ J
  · simpa only [Cedar.field,he,↓reduceIte] using hj.square _ i.property
  · rw [Cedar.field,ite_eq_right he]; exact Submodule.zero_mem _

lemma slope_cancel (ha : α ≠ 0) (x y z : Sky p) :
    (prime p α*x^2 + prime p β*y)/prime p α - slope α β * (y-z) =
      x^2 + slope α β*z := by
  have hp := (map_ne_zero (prime p)).mpr ha
  unfold slope
  field_simp
  ring

end Erdos749.Cedar
