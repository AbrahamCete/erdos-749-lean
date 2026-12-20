import Erdos749.OrchardParabola

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

/-- Half-open interval. Its endpoints will be used in both letters and units. -/
structure Leaf where
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Leaf.stop (l : Leaf) := l.a + l.b
def Leaf.Hit (l : Leaf) (i : ℕ) := l.a ≤ i ∧ i < l.stop
def Leaf.Inside (l u : Leaf) := u.a ≤ l.a ∧ l.stop ≤ u.stop

abbrev Layout := ℕ → Leaf

/-- On each occupied interval the same answer is returned at all its units.
Zero length means "fixed background". -/
structure Clean (r : ℕ) (s : Layout) : Prop where
  valid : ∀ i < r, (s i).b ≠ 0 → (s i).Hit i ∧ (s i).stop ≤ r ∧
    ∀ j, (s i).Hit j → s j = s i
  fix : ∀ i, r ≤ i ∨ (s i).b = 0 → s i = ⟨0, 0⟩

variable {s : Layout}

def spot (d i : ℕ) (l : Leaf) (x : Tape p) : Sky p :=
  if l.b = 0 then unit d i x else
    orbit p (d * (i - l.a)) (read (d * l.b) (clip (d * l.a) (d * l.b) x))

def coordinate (p d r : ℕ) [Fact p.Prime] (s : Layout) (i : Fin r) (x : Tape p) :=
  spot d i.val (s i.val) x

lemma spot_sub (d i : ℕ) (l : Leaf) (x y : Tape p) :
    spot d i l (x - y) = spot d i l x - spot d i l y := by
  unfold spot
  split_ifs
  · exact unit_sub _ _ _ _
  rw [clip_sub, read_sub, map_sub]

lemma spot_eq (d i : ℕ) {l : Leaf} (h : l.b ≠ 0) {x y : Tape p} :
    clip (d * l.a) (d * l.b) x = clip (d * l.a) (d * l.b) y →
    spot d i l x = spot d i l y := by
  intro he
  simp only [spot, h, ↓reduceIte, he]

lemma Leaf.offset {l : Leaf} {i : ℕ} (h : l.Hit i) :
    i - l.a < l.b ∧ l.a + (i - l.a) = i := by
  unfold Hit stop at h
  omega

lemma Leaf.step {l : Leaf} {i : ℕ} (h : i < l.b) : l.Hit (l.a + i) :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩

/-- Simultaneous changes of coordinates on the occupied intervals. -/
theorem spot_exchange {T : Type} (x : T → Tape p) (V : Submodule (Sky p) (T → Sky p))
    (hd : Dyad d) (hs : Clean r s) :
    (∀ i : Fin r, (fun t => unit d i.val (x t)) ∈ V) ↔
      (∀ i : Fin r, (fun t => spot d i.val (s i.val) (x t)) ∈ V) := by
  have hh (i : Fin r) (hi : (s i.val).b ≠ 0) :
      (∀ j : Fin (s i.val).b, (fun t => unit d ((s i.val).a + j.val) (x t)) ∈ V) ↔
      ∀ j : Fin (s i.val).b, (fun t => spot d ((s i.val).a + j.val)
        (s ((s i.val).a + j.val)) (x t)) ∈ V := by
    have e := exchange hd (r := (s i.val).b) rfl
      (Nat.mul_pos hd.pos (Nat.pos_of_ne_zero hi))
      (fun t => clip (d * (s i.val).a) (d * (s i.val).b) (x t)) V
    apply Iff.trans _ (e.trans _)
    · apply forall_congr'
      intro j
      simp only [unit_clip (multiple j.isLt)]
    · apply forall_congr'
      intro j
      rw [(hs.valid i.val i.isLt hi).2.2 _ (Leaf.step j.isLt)]
      simp only [spot, hi, ↓reduceIte, Nat.add_sub_cancel_left]
  constructor
  · intro h i
    by_cases hi : (s i.val).b = 0
    · simpa only [spot, hi, ↓reduceIte] using h i
    have hv := hs.valid i.val i.isLt hi
    have ho := Leaf.offset hv.1
    have hy := (hh i hi).mp (fun j => h ⟨_, (Leaf.step j.isLt).2.trans_le hv.2.1⟩)
      ⟨_, ho.1⟩
    simpa only [ho.2] using hy
  · intro h i
    by_cases hi : (s i.val).b = 0
    · simpa only [spot, hi, ↓reduceIte] using h i
    have hv := hs.valid i.val i.isLt hi
    have ho := Leaf.offset hv.1
    have hy := (hh i hi).mpr (fun j => h ⟨_, (Leaf.step j.isLt).2.trans_le hv.2.1⟩)
      ⟨_, ho.1⟩
    simpa only [ho.2] using hy

end Erdos749.Orchard
