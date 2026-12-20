import Erdos749.OrchardData

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}

namespace Stage

def raw (S : Stage c) (g : ℕ → ZMod p) (x : Tape p) : Tape p := fun i =>
  if h : ∃ l ∈ S.leaves, l.Hit i then factor g h.choose x (i - h.choose.a) else 0

def key (S : Stage c) (x : Tape p) := clip 0 S.h x
def topWord (S : Stage c) (x : Tape p) := clip S.h S.suffix x
def lift (S : Stage c) (x : Tape p) : Tape p := fun i =>
  if S.h ≤ i then x (i - S.h) else 0

def check (S : Stage c) (g : ℕ → ZMod p) (τ : Tape p → Tape p) (x : Tape p) :=
  S.raw g x + S.lift (τ (S.key x))

def shifts (S : Stage c) (p : ℕ) [Fact p.Prime] :=
  tables (words p S.h) (words p S.suffix)

lemma key_mem (S : Stage c) (x : Tape p) : S.key x ∈ words p S.h := clip_mem _ _ _
lemma top_mem (S : Stage c) (x : Tape p) : S.topWord x ∈ words p S.suffix := clip_mem _ _ _

lemma shift_mem (h : τ ∈ S.shifts p) (x : Tape p) : τ (S.key x) ∈ words p S.suffix :=
  (tables_mem.mp h).1 _ (S.key_mem x)

lemma shifts_pos (S : Stage c) (p : ℕ) [Fact p.Prime] : 0 < (S.shifts p).card :=
  tables_pos _ (card_pos.mp (by rw [words_card]; exact pow_pos (Fact.out : p.Prime).pos _))

lemma key_eq : S.key x = S.key y ↔ ∀ i < S.h, x i = y i := by
  simp only [key, clip_eq, zero_add]

lemma key_sub (S : Stage c) (x y : Tape p) : S.key (x - y) = S.key x - S.key y :=
  clip_sub _ _ _ _

lemma key_top (hx : x ∈ words p S.n) (hy : y ∈ words p S.n)
    (h : S.key x = S.key y) (ht : S.topWord x = S.topWord y) : x = y := by
  apply word_ext hx hy
  intro i hi
  rcases lt_or_ge i S.h with hh | hh
  · exact key_eq.mp h _ hh
  have he := clip_eq.mp ht (i - S.h) (by have := S.hs; omega)
  rwa [Nat.add_sub_of_le hh] at he

lemma raw_take (hl : l ∈ S.leaves) (g : ℕ → ZMod p) (x : Tape p) :
    l.take (S.raw g x) = factor g l x := by
  apply word_ext (l.mem _) (graph_mem _ _ _)
  intro i hi
  have h : ∃ u ∈ S.leaves, u.Hit (l.a + i) := ⟨l, hl, Leaf.step hi⟩
  have he := S.leaves_apart h.choose_spec.1 hl h.choose_spec.2 (Leaf.step hi)
  rw [Leaf.take_at _ _ hi, raw, dite_eq_left h, he, Nat.add_sub_cancel_left]
  rfl

lemma raw_mem (S : Stage c) (g : ℕ → ZMod p) (x : Tape p) : S.raw g x ∈ words p S.n := by
  rw [in_words]
  intro i hi
  have h : ¬ ∃ l ∈ S.leaves, l.Hit i := by
    rintro ⟨l, hl, hh⟩
    exact hi.not_gt (hh.2.trans_le (leaves_last hl))
  simp [raw, h]

lemma lift_top (hx : x ∈ words p S.suffix) : S.topWord (S.lift x) = x := by
  apply word_ext (S.top_mem _) hx
  intro i hi
  rw [topWord, clip_at _ _ hi]
  simp [lift]

lemma lift_mem (hx : x ∈ words p S.suffix) : S.lift x ∈ words p S.n := by
  rw [in_words]
  intro i hi
  simp [lift, S.hn.le.trans hi, in_words.mp hx (i - S.h) (by have := S.hs; omega)]

lemma check_mem (h : τ ∈ S.shifts p) (g : ℕ → ZMod p) (x : Tape p) :
    S.check g τ x ∈ words p S.n :=
  clip_words_add (S.raw_mem g x) (lift_mem (shift_mem h _))

lemma lift_low (x : Tape p) (hi : i < S.h) : S.lift x i = 0 := by
  simp [lift, hi.not_ge]

lemma top_add (S : Stage c) (x y : Tape p) :
    S.topWord (x + y) = S.topWord x + S.topWord y := clip_add _ _ _ _

end Stage

/-- Equality of the raw check sums, on one specified portion. -/
def Hold (T S : Stage c) (g : ℕ → ZMod p) (t : Tape p) (W : Finset (Tape p)) (l : Leaf) :=
  Fixed W fun x => l.take (T.raw g x + S.raw g (t - x))

lemma Hold.duet_eq (h : Hold T S g t W l) (hl : l ∈ T.leaves)
    (hu : u ∈ S.leaves) (hv : l.Inside u) : Fixed W (duet g u l t) := by
  intro x hx y hy
  have hh := h x hx y hy
  simp only [Leaf.take_add, Stage.raw_take hl, ← hv.part (S.raw g _),
    Stage.raw_take hu] at hh
  exact hh

end Erdos749.Orchard
