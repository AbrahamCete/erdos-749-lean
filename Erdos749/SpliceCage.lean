import Erdos749.SplicePermit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n} {P : Packet D k} {S : Bands D} {α : Tags k}
variable {Ω Γ I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}
variable {B : ℝ} {L : ℕ} {W : Finset (Word D.width)}

namespace Lane

variable (D : Lane n)

def low (x : Word D.width) : Word D.a := bot D.a x
def high (x : Word D.width) : Word (n-D.b) := top D.a (n-D.b) x
def mid (b : ℕ) (x : Word D.width) : Word (b-D.b) := bot (b-D.b) (D.high x)
def endAt (b : ℕ) (x : Word D.width) : Word (n-b) := top (b-D.b) (n-b) (D.high x)

@[simp] lemma low_val (x : ℕ) : D.low (D.front x) = (x:Word D.a) := D.front_low x
@[simp] lemma high_val (x : ℕ) : D.high (D.front x) = cut D.b n x := D.front_high x
lemma mid_val (h : b ≤ n) (x : ℕ) : D.mid b (D.front x) = cut D.b b x := by
  rw [mid, high_val, bottom h]
lemma end_val (ha : D.b ≤ b) (h : b ≤ n) (x : ℕ) :
    D.endAt b (D.front x) = cut b n x := by
  rw [endAt, high_val, upper ha h]

def cage (b : ℕ) (X : Finset (Word D.a)) (Y : Finset (Word (b-D.b)))
    (Z : Finset (Word (n-b))) := tensor D.width X (tensor (n-D.b) Y Z)

def aim (b : ℕ) (x : Word D.a) (y : Word (b-D.b)) (z : Word (n-b)) (p : Ports) :=
  join D.width x
    (join (n-D.b) y (z+(p.1.val:Word (n-b))) + (p.2.val:Word (n-D.b)))

lemma cage_size (ha : D.b ≤ b) (hb : b ≤ n)
    (X : Finset (Word D.a)) (Y : Finset (Word (b-D.b))) (Z : Finset (Word (n-b))) :
    (D.cage b X Y Z).card = X.card*(Y.card*Z.card) := by
  rw [cage, tensor_size D.width_def, tensor_size (by omega)]

lemma aimed (ha : D.b ≤ b) (hb : b ≤ n)
    {X : Finset (Word D.a)} {Y : Finset (Word (b-D.b))} {Z : Finset (Word (n-b))}
    {x : Word D.a} {y : Word (b-D.b)} {z : Word (n-b)} {w : Word D.width}
    (hx : x-D.low w ∈ X) (hy : y-D.mid b w ∈ Y) (hz : z-D.endAt b w ∈ Z) :
    ∃ p, D.aim b x y z p - w ∈ D.cage b X Y Z := by
  have he : b-D.b + (n-b) = n-D.b := by omega
  let R := join (n-D.b) (y-D.mid b w) (z-D.endAt b w)
  let U := join D.width (x-D.low w) R
  have hR : R ∈ tensor (n-D.b) Y Z := by
    rw [tensor_mem he]
    exact ⟨by rwa [bot_join he],by rwa [top_join he]⟩
  have hU : U ∈ D.cage b X Y Z := by
    rw [cage, tensor_mem D.width_def]
    exact ⟨by rwa [bot_join D.width_def],by rwa [top_join D.width_def]⟩
  obtain ⟨e,he',hh⟩ := add_menu he (D.high w) R y z
    (by change D.mid b w + bot _ (join _ _ _) = _; rw [bot_join he,add_sub_cancel])
    (by change D.endAt b w + top _ _ (join _ _ _) = _; rw [top_join he,add_sub_cancel])
  obtain ⟨f,hf,hg⟩ := add_menu D.width_def w U x (join (n-D.b) y (z+(e:Word (n-b))))
    (by change D.low w + bot _ (join _ _ _) = _; rw [bot_join D.width_def,add_sub_cancel])
    (by unfold U; rw [top_join D.width_def]; exact hh)
  refine ⟨(⟨e,he'⟩,⟨f,hf⟩),?_⟩
  unfold aim
  dsimp only
  rwa [← hg,add_sub_cancel_left]

end Lane

end Erdos749.Splice
