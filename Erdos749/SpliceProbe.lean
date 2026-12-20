import Erdos749.SpliceCage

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

variable {A : Finset (Finset (Word D.width))}
variable {Y : Finset (Word (b-D.b))} {X : Finset (Word D.a)} {Z : Finset (Word (n-b))}

def tests (P : Packet D k) (b : ℕ)
    (X : Finset (Word D.a)) (Y : Finset (Word (b-D.b))) (Z : Finset (Word (n-b)))
    (x : Word D.a) (y : Word (b-D.b)) (z : Word (n-b)) :=
  P.tickets.filter fun w =>
    x-D.low w.2 ∈ X ∧ y-D.mid b w.2 ∈ Y ∧ z-D.endAt b w.2 ∈ Z

lemma test_bound (ha : D.b ≤ b) (hb : b ≤ n) (hr : Regular P A L)
    (hw : D.cage b X Y Z ∈ A) (x : Word D.a) (y : Word (b-D.b)) (z : Word (n-b)) :
    (tests P b X Y Z x y z).card ≤ 4 * quota D L k (D.cage b X Y Z) := by
  let f := D.aim b x y z
  have he : (univ : Finset Ports).card = 4 := card_univ.trans port_card
  rw [← he]
  apply by_bound _ _ _ (fun i => P.query (D.cage b X Y Z) (f i))
  · intro w hw'
    obtain ⟨ht,hx,hy,hz⟩ := mem_filter.mp hw'
    obtain ⟨p,hp⟩ := D.aimed ha hb hx hy hz
    exact ⟨p,mem_univ _,mem_filter.mpr ⟨ht,hp⟩⟩
  exact fun _ _ => hr _ hw _

def pinpoint (D : Lane n) (b : ℕ) (Y : Finset (Word (b-D.b))) :=
  D.cage b {0} Y {0}

def fixAt (P : Packet D k) (b : ℕ) (Y : Finset (Word (b-D.b)))
    (x : Word D.a) (y : Word (b-D.b)) (z : Word (n-b)) :=
  tests P b {0} Y {0} x y z

lemma mem_fixAt {t : Tags k × Word D.width} {x : Word D.a} {y : Word (b-D.b)}
    {z : Word (n-b)} : t ∈ fixAt P b Y x y z ↔
      t ∈ P.tickets ∧ D.low t.2 = x ∧ y-D.mid b t.2 ∈ Y ∧ D.endAt b t.2 = z := by
  simp [fixAt, tests, sub_eq_zero, eq_comm (a := x), eq_comm (a := z)]

lemma point_size (ha : D.b ≤ b) (hb : b ≤ n) (hy : Y.card ≤ 2^(b-D.b)) :
    (pinpoint D b Y).card ≤ 2^(D.width-D.a) := by
  rw [pinpoint,D.cage_size ha hb, card_singleton,card_singleton,mul_one,one_mul]
  exact hy.trans (Nat.pow_le_pow_right (by decide) (by unfold Lane.width; omega))

lemma pin_bound (ha : D.b ≤ b) (hb : b ≤ n) (hr : Regular P A L)
    (hw : pinpoint D b Y ∈ A) (hy : Y.card ≤ 2^(b-D.b))
    (x : Word D.a) (y : Word (b-D.b)) (z : Word (n-b)) :
    (fixAt P b Y x y z).card ≤ 4*L := by
  have hh := test_bound ha hb hr hw x y z
  have hu : (D.cage b {0} Y {0}).card ≤ 2^(D.width-D.a) := point_size ha hb hy
  rwa [quota, ite_eq_left hu] at hh

end Erdos749.Splice
