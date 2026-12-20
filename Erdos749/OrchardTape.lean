import Erdos749.OrchardFields

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

abbrev Tape (p : ℕ) := ℕ → ZMod p

def pad (x : Fin n → ZMod p) : Tape p := fun i => if h : i < n then x ⟨i, h⟩ else 0

def words (p n : ℕ) [Fact p.Prime] : Finset (Tape p) :=
  univ.image (pad (p := p) (n := n))

lemma pad_injective : Function.Injective (pad (p := p) (n := n)) := by
  intro x y he
  ext i
  simpa [pad] using congrFun he i.val

@[simp] lemma words_card : (words p n).card = p ^ n := by
  rw [words, card_image_of_injective _ pad_injective]
  simp [ZMod.card]

@[simp] lemma in_words {x : Tape p} : x ∈ words p n ↔ ∀ i ≥ n, x i = 0 := by
  constructor
  · intro h
    obtain ⟨y, -, rfl⟩ := mem_image.mp h
    exact fun i hi => by simp [pad, not_lt.mpr hi]
  · intro h
    refine mem_image.mpr ⟨fun i => x i.val, mem_univ _, ?_⟩
    ext i
    by_cases hi : i < n
    · simp [pad, hi]
    · simp [pad, hi, h i (le_of_not_gt hi)]

lemma word_ext {x y : Tape p} (hx : x ∈ words p n) (hy : y ∈ words p n)
    (h : ∀ i < n, x i = y i) : x = y := by
  ext i
  rcases lt_or_ge i n with hi | hi
  · exact h _ hi
  · rw [in_words.mp hx _ hi, in_words.mp hy _ hi]

def clip (a n : ℕ) (x : Tape p) : Tape p := pad (n := n) fun i => x (a + i.val)

lemma clip_mem (a n : ℕ) (x : Tape p) : clip a n x ∈ words p n :=
  mem_image.mpr ⟨_, mem_univ _, rfl⟩

lemma clip_at (a : ℕ) (x : Tape p) {i : ℕ} (hi : i < n) :
    clip a n x i = x (a + i) := by simp [clip, pad, hi]

lemma clip_eq {a : ℕ} {x y : Tape p} :
    clip a n x = clip a n y ↔ ∀ i < n, x (a + i) = y (a + i) := by
  constructor
  · intro h i hi
    rw [← clip_at a x hi, h, clip_at a y hi]
  · intro h
    apply word_ext (clip_mem _ _ _) (clip_mem _ _ _)
    intro i hi
    rw [clip_at _ _ hi, clip_at _ _ hi, h i hi]

lemma clip_self {x : Tape p} (hx : x ∈ words p n) : clip 0 n x = x := by
  apply word_ext (clip_mem _ _ _) hx
  intro i hi
  rw [clip_at _ _ hi, zero_add]

lemma clip_clip {a b : ℕ} (x : Tape p) (h : b + d ≤ n) :
    clip b d (clip a n x) = clip (a + b) d x := by
  apply word_ext (clip_mem _ _ _) (clip_mem _ _ _)
  intro i hi
  rw [clip_at _ _ hi, clip_at _ _ (show b + i < n by omega), clip_at _ _ hi, add_assoc]

lemma clip_add (a n : ℕ) (x y : Tape p) :
    clip a n (x + y) = clip a n x + clip a n y := by
  ext i
  by_cases hi : i < n <;> simp [clip, pad, hi]

lemma clip_sub (a n : ℕ) (x y : Tape p) :
    clip a n (x - y) = clip a n x - clip a n y := by
  ext i
  by_cases hi : i < n <;> simp [clip, pad, hi]

/-- Concatenation at constant stride. -/
def join (d : ℕ) (x : Fin r → Tape p) : Tape p := fun i =>
  if h : i / d < r then x ⟨i / d, h⟩ (i % d) else 0

lemma join_at (hd : 0 < d) (x : Fin r → Tape p) (i : Fin r) {j : ℕ} (hj : j < d) :
    join d x (d * i.val + j) = x i j := by
  simp [join, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

lemma clip_join (hd : 0 < d) (x : Fin r → Tape p) (i : Fin r) :
    clip (d * i.val) d (join d x) = clip 0 d (x i) := by
  apply word_ext (clip_mem _ _ _) (clip_mem _ _ _)
  intro j hj
  rw [clip_at _ _ hj, clip_at _ _ hj, zero_add, join_at hd x i hj]

lemma join_mem (hd : 0 < d) (x : Fin r → Tape p) : join d x ∈ words p (d * r) := by
  rw [in_words]
  intro i hi
  have h : ¬ i / d < r := by rw [Nat.div_lt_iff_lt_mul hd, mul_comm]; omega
  simp [join, h]

end Erdos749.Orchard
