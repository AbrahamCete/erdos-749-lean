import Erdos749.OrchardCurve

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {D i j a k : ℕ} {l u v : Leaf} {S : Finset Leaf}

namespace Leaf

lemma Hit.pos (h : l.Hit i) : 0 < l.b := by unfold Hit stop at h; omega

lemma Inside.hit (h : l.Inside u) (hi : l.Hit i) : u.Hit i :=
  ⟨h.1.trans hi.1, hi.2.trans_le h.2⟩

lemma Inside.trans (h : l.Inside u) (h' : u.Inside v) : l.Inside v :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩

lemma Inside.length (h : l.Inside u) : l.b ≤ u.b := by unfold Inside stop at h; omega

lemma Inside.strict (h : l.Inside u) (hne : l ≠ u) : l.b < u.b := by
  rcases h.length.eq_or_lt with he | he
  · have ha : l.a = u.a := by unfold Inside stop at h; omega
    exact (hne (by cases l; cases u; simp_all)).elim
  exact he

lemma Inside.limit (h : l.Inside u) : l.a - u.a + l.b ≤ u.b := by
  unfold Inside stop at h
  omega

lemma self (l : Leaf) : l.Inside l := ⟨le_rfl, le_rfl⟩

def take (l : Leaf) (x : Tape p) := clip l.a l.b x

lemma mem (l : Leaf) (x : Tape p) : l.take x ∈ words p l.b := clip_mem _ _ _

lemma take_at (l : Leaf) (x : Tape p) (hi : i < l.b) : l.take x i = x (l.a + i) :=
  clip_at _ _ hi

lemma take_ext {x y : Tape p} : l.take x = l.take y ↔ ∀ i, l.Hit i → x i = y i := by
  rw [take, take, clip_eq]
  constructor
  · intro h i hi
    have hh := h _ (offset hi).1
    rwa [(offset hi).2] at hh
  · exact fun h i hi => h _ (step hi)

lemma take_add (l : Leaf) (x y : Tape p) : l.take (x + y) = l.take x + l.take y :=
  clip_add _ _ _ _
lemma take_sub (l : Leaf) (x y : Tape p) : l.take (x - y) = l.take x - l.take y :=
  clip_sub _ _ _ _

def part (u l : Leaf) (x : Tape p) := clip (l.a - u.a) l.b x

lemma Inside.part (h : l.Inside u) (x : Tape p) : u.part l (u.take x) = l.take x := by
  unfold Leaf.part take
  rw [clip_clip x h.limit, Nat.add_sub_of_le h.1]

def align (d : ℕ) (u l : Leaf) := d ∣ l.a - u.a ∧ d ∣ l.b

def reduce (d : ℕ) (u l : Leaf) : Leaf := ⟨(l.a - u.a) / d, l.b / d⟩

lemma recover (h : align d u l) : d * (reduce d u l).a = l.a - u.a ∧
    d * (reduce d u l).b = l.b := ⟨Nat.mul_div_cancel' h.1, Nat.mul_div_cancel' h.2⟩

lemma recovered (h : align d u l) (x : Tape p) : track d (reduce d u l) x = u.part l x := by
  rw [track, (recover h).1, (recover h).2]; rfl

lemma hit_reduced (h : l.Inside u) (ha : align d u l) {k : ℕ}
    (hk : k < d) : l.Hit (u.a + (d * i + k)) ↔ (reduce d u l).Hit i := by
  have he := recover ha
  have hl : l.a = u.a + d * (reduce d u l).a := by rw [he.1, Nat.add_sub_of_le h.1]
  have hr : l.stop = u.a + d * (reduce d u l).stop := by
    rw [stop, stop, mul_add, he.2, ← add_assoc, ← hl]
  have e (b : ℕ) : d * b ≤ d * i + k ↔ b ≤ i := by
    constructor
    · intro h'
      by_contra! h''
      have hh := multiple (a := d) h''
      omega
    · intro h'
      exact (Nat.mul_le_mul_left d h').trans (Nat.le_add_right _ _)
  have he' := e (reduce d u l).a
  have he'' := e (reduce d u l).stop
  unfold Hit
  omega

lemma reduced_stop (hd : 0 < d) (he : d * r = u.b)
    (h : l.Inside u) (ha : align d u l) : (reduce d u l).stop ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [stop, mul_add, (recover ha).1, (recover ha).2, he]
  exact h.limit

end Leaf

def Apart (S : Finset Leaf) := ∀ ⦃l⦄, l ∈ S → ∀ ⦃u⦄, u ∈ S →
  ∀ ⦃i⦄, l.Hit i → u.Hit i → l = u

lemma Apart.subset {T : Finset Leaf} (h : Apart S) (ht : T ⊆ S) : Apart T :=
  fun _ hl _ hu _ hi hi' => h (ht hl) (ht hu) hi hi'

end Erdos749.Orchard
