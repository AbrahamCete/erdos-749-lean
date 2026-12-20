import Erdos749.SplicePacket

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

abbrev Dice (Ω : Type) (n k : ℕ) := Draw Ω (Word n) k

def print (D : Lane n) (f : Ω → Finset (Word D.width)) (w : Dice Ω n k) : Packet D k :=
  ⟨f ∘ w.1,w.2⟩

lemma cover_law [Fintype I] [Nonempty I] {X : Ω → ℝ} (hb : 0 < b₀)
    (Y : I → Ω → ℝ) (hy : ∀ i, Light (Y i) b₀ u₀)
    (h : ∀ w, 0 ≤ X w ∧ X w ≤ ∑ i, Y i w) :
    Light X (Fintype.card I*b₀) (Fintype.card I*u₀) := by
  have hh := Light.cover (X := X) univ univ_nonempty (by norm_num : (0:ℝ) < 1)
    hb (by rw [card_univ] : ((univ : Finset I).card : ℝ) ≤ Fintype.card I) Y
    (fun i _ => hy i) (fun w => by rw [one_mul]; exact h w)
  rwa [one_mul] at hh

lemma layer_law [Fintype I] [Nonempty I] {X : Dice Ω n k → ℝ}
    (hb : 0 < b₀) (Y : Phase (Word n) k → Tags k → I → Ω → ℝ)
    (hy : ∀ u i j, Light (Y u i j) b₀ u₀)
    (h : ∀ w, 0 ≤ X w ∧ X w ≤ ∑ i, ∑ j, Y w.2 i j (w.1 i))
    (hn : ∀ u i j x, 0 ≤ Y u i j x) :
    Light X (Fintype.card I*b₀) (2*k*(Fintype.card I*u₀)) := by
  apply left_light (fun i j => X (i,j))
  intro u
  have ht := independent (ι := Tags k) (fun i w => ∑ j, Y u i j w)
    (fun _ => (Fintype.card I:ℝ)*u₀)
    (fun i => cover_law hb (Y u i) (hy u i)
      (fun w => ⟨sum_nonneg (fun j _ => hn u i j w),le_rfl⟩))
  rw [sum_const, nsmul_eq_mul, card_univ, show Fintype.card (Tags k) = 2*k by simp [Tags],
    Nat.cast_mul, Nat.cast_ofNat] at ht
  exact smaller (by positivity) (Loom.change_fintype ht) (fun w => (h (w,u)).2)

lemma paint_law [Nonempty Ω] (S : Bands D) (hs : ∀ i, (S i).card = s)
    (hr : ∀ i, (f i).card = r) (hc : ∀ i j, Bound (f i) (f j) p)
    (ht : Bound (S false) (S true) 1) (hm : 0 < mean (Word n) k (r*s))
    {η : ℝ} (hη : 0 < η) (h : 4*(↑(8*p : ℕ):ℝ) ≤ η * mean (Word n) k (r*s)) :
    Safe (fun w : Dice Ω n k => (lost ((print D f w).store S) : ℝ) ≤ η*4^n) (1/4) := by
  have he : (Fintype.card (Word n):ℝ) = 4^n := by rw [word_card]; push_cast; rfl
  rw [← he]
  apply avg_right (P := fun i j => (lost ((print D f (i,j)).store S) : ℝ) ≤ _)
  intro i
  let P := print D f (k := k) (i,fun _ => 0)
  exact coverage (P.raw_size S (fun _ => hr _) hs)
    (P.opp S (fun _ _ => hc _ _) ht) hm hη h

end Erdos749.Splice
