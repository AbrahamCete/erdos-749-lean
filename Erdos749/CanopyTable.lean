import Erdos749.CanopyAnchor

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}

abbrev Row (p : ℕ) := ℕ × ℕ × Tape p
abbrev Address (p : ℕ) := Row p × ℕ
abbrev Table (p : ℕ) := Address p → ZMod p

variable {f f' : Table p} {J : Finset ℕ}

namespace Shell

def row (S : Shell c) (s : ℕ) (x : Tape p) : Row p :=
  (S.n, s, fun i => if beginAt S s ≤ i ∧ i < S.key s then x i else 0)

def cells (S : Shell c) (s : ℕ) (x : Tape p) : Finset (Address p) :=
  {S.row s x} ×ˢ S.band s

def shift (S : Shell c) (J : Finset ℕ) (f : Table p) (x : Tape p) : Tape p := fun i =>
  ∑ j ∈ J, if i ∈ S.band j then f (S.row j x, i) else 0

def check (S : Shell c) (g : ℕ → ZMod p) (f : Table p) (x : Tape p) :=
  S.raw g x + S.shift S.active f x

lemma row_eq : S.row s x = S.row s y ↔
    ∀ i, beginAt S s ≤ i → i < S.key s → x i = y i := by
  simp only [row, Prod.mk.injEq, true_and, funext_iff]
  constructor
  · intro h i hi hh
    simpa [hi, hh] using h i
  · intro h i
    split
    next hi => exact h i hi.1 hi.2
    next => rfl

lemma row_prefix (h : clip 0 a x = clip 0 a y) (ha : S.key s ≤ a) :
    S.row s x = S.row s y :=
  row_eq.mpr (fun i _ hi => initial_eq.mp h i (hi.trans_le ha))

lemma row_bound (S : Shell c) (s : ℕ) (x : Tape p) : (S.row s x).2.2 ∈ words p S.n := by
  rw [in_words]
  intro i hi
  have hh := S.key_le s
  simp [row, show ¬ i < S.key s by omega]

lemma cells_iff {q : Address p} : q ∈ S.cells s x ↔ q.1 = S.row s x ∧ q.2 ∈ S.band s := by
  simp only [cells, mem_product, mem_singleton]

lemma cells_card (S : Shell c) (s : ℕ) (x : Tape p) : (S.cells s x).card = s := by
  simp [cells, band_card]

lemma shift_on (hJ : J ⊆ S.active) (hs : s ∈ J) (hi : i ∈ S.band s) :
    S.shift J f x i = f (S.row s x, i) := by
  unfold shift
  rw [sum_eq_single_of_mem s hs, ite_eq_left hi]
  intro j hj hne
  exact ite_eq_right (fun hx => hne (band_overlap (hJ hj) (hJ hs) hx hi))

lemma shift_off (hJ : ∀ j ∈ J, i ∉ S.band j) : S.shift J f x i = 0 :=
  sum_eq_zero fun j hj => ite_eq_right (hJ j hj)

lemma shift_same (he : ∀ j ∈ J, i ∈ S.band j → f (S.row j x, i) = f' (S.row j y, i)) :
    S.shift J f x i = S.shift J f' y i := by
  unfold shift
  apply sum_congr rfl
  intro j hj
  split
  next hi => exact he j hj hi
  next => rfl

lemma shift_mem (S : Shell c) (f : Table p) (x : Tape p) : S.shift S.active f x ∈ words p S.n :=
  in_words.mpr (fun _ hi => shift_off fun _ hj hh => hi.not_gt (band_end hj hh))

lemma check_mem (S : Shell c) (g : ℕ → ZMod p) (f : Table p) (x : Tape p) :
    S.check g f x ∈ words p S.n :=
  clip_words_add (S.raw_mem g x) (S.shift_mem f x)

end Shell

/-- Translated check sums of the two words, given the data sum. -/
def target (T S : Shell c) (g : ℕ → ZMod p) (f : Table p) (t x : Tape p) :=
  T.check g f x + S.check g f (t-x)

def mixed (T S : Shell c) (g : ℕ → ZMod p) (t x : Tape p) :=
  T.raw g x + S.raw g (t-x)

lemma target_sum (T S : Shell c) (g : ℕ → ZMod p) (f : Table p) (t x : Tape p) :
    target T S g f t x = mixed T S g t x + T.shift T.active f x + S.shift S.active f (t-x) := by
  unfold target mixed Shell.check
  abel

lemma Far.inj (h : Far T S s) (hx : x ∈ words p T.n) (hy : y ∈ words p T.n)
    (hf : clip 0 (anchor T S s) x = clip 0 (anchor T S s) y)
    (he : S.row s (t-x) = S.row s (t-y)) : x = y := by
  apply word_ext hx hy
  intro i hi
  rcases lt_or_ge i (anchor T S s) with ha | ha
  · exact initial_eq.mp hf _ ha
  · have hh := Shell.row_eq.mp he i (h.window.2.trans ha) (hi.trans_le h.first)
    rw [Pi.sub_apply, Pi.sub_apply] at hh
    exact sub_right_inj.mp hh

end Erdos749.Canopy
