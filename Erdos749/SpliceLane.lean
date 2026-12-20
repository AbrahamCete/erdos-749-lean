import Erdos749.SpliceSum

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

structure Lane (n : ℕ) where
  a : ℕ
  b : ℕ
  left : a ≤ b
  right : b ≤ n

namespace Lane

variable (D : Lane n)

def width := D.a + (n-D.b)
def gap := D.b-D.a

lemma width_def : D.a + (n-D.b) = D.width := rfl
lemma gap_def : D.a + D.gap = D.b := Nat.add_sub_of_le D.left
lemma width_gap : D.width + D.gap = n := by
  have := D.left
  have := D.right
  unfold width gap
  omega

def front (x : ℕ) := join D.width (x:Word D.a) (cut D.b n x)
def body (x : ℕ) : Word D.gap := cut D.a D.b x

@[simp] lemma front_low (x : ℕ) : bot D.a (D.front x) = (x:Word D.a) :=
  bot_join D.width_def _ _

@[simp] lemma front_high (x : ℕ) : top D.a (n-D.b) (D.front x) = cut D.b n x :=
  top_join D.width_def _ _

lemma front_eq {x y : ℕ} (h : (x:Word n) = (y:Word n)) : D.front x = D.front y := by
  rw [front,front,cast_down (D.left.trans D.right) h, prefix_cut le_rfl h]

lemma body_eq {x y : ℕ} (h : (x:Word n) = (y:Word n)) : D.body x = D.body y :=
  prefix_cut D.right h

lemma eq {x y : ℕ} (hf : D.front x = D.front y) (hb : D.body x = D.body y) :
    (x:Word n) = (y:Word n) := by
  apply cast_ext D.right
  · apply cast_ext D.left _ hb
    rw [← D.front_low, hf, D.front_low]
  rw [← D.front_high, hf, D.front_high]

def splice (x : Word D.width) (y : Word D.gap) :=
  join n (join D.b (bot D.a x) y) (top D.a (n-D.b) x)

lemma splice_front (x : Word D.width) (y : Word D.gap) :
    D.front (D.splice x y).val = x := by
  have ht := Nat.add_sub_of_le D.right
  have hh := bot_join ht (join D.b (bot D.a x) y) (top D.a (n-D.b) x)
  apply word_ext D.width_def
  · rw [front_low, ← bot_cast D.left]
    exact (congrArg (bot D.a) hh).trans (bot_join D.gap_def _ _)
  rw [front_high]
  exact top_join ht _ _

lemma splice_body (x : Word D.width) (y : Word D.gap) :
    D.body (D.splice x y).val = y := by
  have ht := Nat.add_sub_of_le D.right
  have hh := bot_join ht (join D.b (bot D.a x) y) (top D.a (n-D.b) x)
  rw [body, ← cut_val (a := D.a) (c := D.b) le_rfl]
  exact (congrArg (top D.a D.gap) hh).trans (top_join D.gap_def _ _)

def deck (s : Finset (Word D.width)) (t : Finset (Word D.gap)) :=
  univ.filter (fun x : Word n => D.front x.val ∈ s ∧ D.body x.val ∈ t)

@[simp] lemma mem_deck {s : Finset (Word D.width)} {t : Finset (Word D.gap)}
    {x : Word n} : x ∈ D.deck s t ↔ D.front x.val ∈ s ∧ D.body x.val ∈ t := by simp [deck]

lemma deck_size (s : Finset (Word D.width)) (t : Finset (Word D.gap)) :
    (D.deck s t).card = s.card * t.card := by
  rw [← card_product]
  apply card_bij (fun x _ => (D.front x.val, D.body x.val))
  · intro x hx
    exact mem_product.mpr ((D.mem_deck).mp hx)
  · intro x _ y _ he
    simpa using D.eq (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro ⟨p,q⟩ hp
    have hh := mem_product.mp hp
    refine ⟨D.splice p q,?_,?_⟩
    · rwa [D.mem_deck, D.splice_front, D.splice_body]
    exact Prod.ext (D.splice_front ..) (D.splice_body ..)

end Lane

end Erdos749.Splice
