import Erdos749.OrchardLeaf

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {D i j a k : ℕ} {l u v : Leaf} {S : Finset Leaf}

def Grid (d : ℕ) (u : Leaf) (S : Finset Leaf) := ∀ l ∈ S, l.Inside u → Leaf.align d u l

def pick (d : ℕ) (u : Leaf) (S : Finset Leaf) : Layout := fun i =>
  if h : ∃ l ∈ S, l.Inside u ∧ (Leaf.reduce d u l).Hit i
    then Leaf.reduce d u h.choose else ⟨0, 0⟩

lemma pick_eq (hd : 0 < d) (hs : Apart S) (hg : Grid d u S)
    (hl : l ∈ S) (hv : l.Inside u) (hi : (Leaf.reduce d u l).Hit i) :
    pick d u S i = Leaf.reduce d u l := by
  have h : ∃ l ∈ S, l.Inside u ∧ (Leaf.reduce d u l).Hit i := ⟨l, hl, hv, hi⟩
  have hh := h.choose_spec
  have he := hs hh.1 hl
    ((Leaf.hit_reduced hh.2.1 (hg _ hh.1 hh.2.1) hd).mpr hh.2.2)
    ((Leaf.hit_reduced hv (hg _ hl hv) hd).mpr hi)
  rw [pick, dite_eq_left h, he]

lemma pick_live (h : (pick d u S i).b ≠ 0) :
    ∃ l ∈ S, l.Inside u ∧ (Leaf.reduce d u l).Hit i ∧ pick d u S i = Leaf.reduce d u l := by
  unfold pick at *
  split_ifs at * with he
  · have hh := he.choose_spec
    exact ⟨_, hh.1, hh.2.1, hh.2.2, rfl⟩
  exact (h rfl).elim

lemma clean (hd : 0 < d) (he : d * r = u.b) (hs : Apart S) (hg : Grid d u S) :
    Clean r (pick d u S) where
  valid i _ h := by
    obtain ⟨l, hl, hv, hi, hh⟩ := pick_live h
    rw [hh]
    exact ⟨hi, Leaf.reduced_stop hd he hv (hg _ hl hv), fun _ => pick_eq hd hs hg hl hv⟩
  fix i h := by
    unfold pick at *
    split_ifs at * with h'
    · obtain ⟨hl, hv, hi⟩ := h'.choose_spec
      have hh := hi.2.trans_le (Leaf.reduced_stop hd he hv (hg _ hl hv))
      have hp := hi.pos
      omega
    · rfl

lemma clean_strict (he : d * r = u.b) (hu : 0 < u.b)
    (hg : Grid d u S) (hne : u ∉ S) (i : ℕ) :
    (pick d u S i).b < r := by
  by_cases h : (pick d u S i).b = 0
  · rw [h]; exact Nat.pos_of_ne_zero fun hr => by simp [← he, hr] at hu
  obtain ⟨l, hl, hv, -, hh⟩ := pick_live h
  apply Nat.lt_of_mul_lt_mul_left
  rw [hh, (Leaf.recover (hg _ hl hv)).2, he]
  exact hv.strict (fun e => hne (e ▸ hl))

variable {T : Finset (Tape p)}

def Frozen (u : Leaf) (S : Finset Leaf) (T : Finset (Tape p)) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ i, u.Hit i → x i ≠ y i → ∃ l ∈ S, l.Inside u ∧ l.Hit i

lemma Frozen.unit_eq (h : Frozen u S T) (hd : 0 < d) (he : d * r = u.b)
    (hs : Apart S) (hg : Grid d u S)
    {x y : Tape p} (hx : x ∈ T) (hy : y ∈ T) (hi : i < r)
    (heq : (pick d u S i).b = 0) : unit d i (u.take x) = unit d i (u.take y) := by
  rw [unit_iff]
  intro j hj
  have hj' : d * i + j < u.b := by
    have hh := multiple (a := d) hi
    omega
  rw [Leaf.take_at _ _ hj', Leaf.take_at _ _ hj']
  by_contra hn
  obtain ⟨l, hl, hv, ht⟩ := h x hx y hy _ (Leaf.step hj') hn
  have hh := (Leaf.hit_reduced hv (hg _ hl hv) hj).mp ht
  rw [pick_eq hd hs hg hl hv hh] at heq
  exact hh.pos.ne' heq

end Erdos749.Orchard
