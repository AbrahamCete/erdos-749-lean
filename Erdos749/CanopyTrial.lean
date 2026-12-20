import Erdos749.CanopyPrefix

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}

def middle (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (f : Table p) (t x : Tape p) :=
  mixed T S g t x + T.shift (fine T s) f x

def upper (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (f : Table p) (t x : Tape p) : Tape p :=
  fun i => mixed T S g t x i + f (S.row s (t-x), i)

structure Pass (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p)
    (t z x : Tape p) (f : Table p) : Prop where
  low : ∀ i, anchor T S s ≤ i → i < T.n → middle T S s g f t x i = z i
  high : ∀ i ∈ S.band s, upper T S s g f t x i = z i

def sample (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (f : Table p) (t x : Tape p) : Tape p :=
  fun i => if i < T.n then middle T S s g f t x i else upper T S s g f t x i

namespace Far

lemma high_eq (h : Far T S s) (hi : i ∈ S.band s) :
    target T S g f t x i = upper T S s g f t x i := by
  have he := in_words.mp (T.shift_mem f x) _ (h.past hi)
  rw [target_sum, Pi.add_apply, Pi.add_apply, Shell.shift_on (Subset.refl _) h.live hi, he,
    add_zero]
  rfl

lemma low_eq (h : Far T S s) (hi : i < T.n)
    (he : clip 0 (anchor T S s) x = clip 0 (anchor T S s) y)
    (ht : target T S g f t x = target T S g f t y) :
    middle T S s g f t x i = middle T S s g f t y i := by
  have hu : S.shift S.active f (t-x) i = S.shift S.active f (t-y) i := by
    apply Shell.shift_same
    intro j hj hh
    rw [Shell.row_prefix (sub_initial he t) (h.settled hj hh hi)]
  have hh := congrFun ht i
  simp only [target_sum, Pi.add_apply, hu, add_left_inj] at hh
  by_cases hx : ∃ j ∈ fine T s, i ∈ T.band j
  · obtain ⟨j, hj, hj'⟩ := hx
    have ha := (fine_iff.mp hj).1
    rw [Shell.shift_on (Subset.refl _) ha hj', Shell.shift_on (Subset.refl _) ha hj'] at hh
    unfold middle
    have hf : fine T s ⊆ T.active := filter_subset _ _
    rw [Pi.add_apply, Pi.add_apply, Shell.shift_on hf hj hj', Shell.shift_on hf hj hj']
    exact hh
  · push Not at hx
    have hl : T.shift T.active f x i = T.shift T.active f y i := by
      apply Shell.shift_same
      intro j hj hh
      have hh' : s < j := lt_of_not_ge fun h' => hx _ (fine_iff.mpr ⟨hj,h'⟩) hh
      rw [Shell.row_prefix he (h.stationary hj hh')]
    rw [hl, add_left_inj] at hh
    unfold middle
    rw [Pi.add_apply, Pi.add_apply, Shell.shift_off hx, Shell.shift_off hx, hh]

lemma sampled (h : Far T S s)
    (he : clip 0 (anchor T S s) x = clip 0 (anchor T S s) y)
    (ht : target T S g f t x = target T S g f t y) :
    Pass T S s g t (sample T S s g f t y) x f := by
  constructor
  · intro i _ hi
    rw [sample, ite_eq_left hi]
    exact h.low_eq hi he ht
  · intro i hi
    rw [sample, ite_eq_right (not_lt.mpr (h.past hi)), ← h.high_eq hi, ← h.high_eq hi, ht]

end Far

lemma Pass.entry (h : Far T S s) (hx : Pass T S s g t z x f)
    (hj : j ∈ fine T s) (hi : i ∈ T.band j) :
    mixed T S g t x i + f (T.row j x, i) = z i := by
  have hs := h.suffix hj hi
  have hh := hx.low _ hs.1 hs.2
  have hf : fine T s ⊆ T.active := filter_subset _ _
  rwa [middle, Pi.add_apply, Shell.shift_on hf hj hi] at hh

lemma Pass.new_upper (hx : Pass T S s g t z x f) (hy : Pass T S s g t z x f')
    (hi : i ∈ S.band s) : f (S.row s (t-x), i) = f' (S.row s (t-x), i) :=
  add_left_cancel ((hx.high i hi).trans (hy.high i hi).symm)

lemma Pass.new_lower (h : Far T S s)
    (hx : Pass T S s g t z x f) (hy : Pass T S s g t z x f')
    (hj : j ∈ fine T s) (hi : i ∈ T.band j) :
    f (T.row j x, i) = f' (T.row j x, i) :=
  add_left_cancel ((hx.entry h hj hi).trans (hy.entry h hj hi).symm)

end Erdos749.Canopy
