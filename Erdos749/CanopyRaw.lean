import Erdos749.CanopyFrame

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}

namespace Shell

def raw (S : Shell c) (g : ℕ → ZMod p) (x : Tape p) : Tape p := fun i =>
  if h : ∃ l ∈ S.leaves, l.Hit i then factor g h.choose x (i - h.choose.a) else 0

lemma raw_take (hl : l ∈ S.leaves) (g : ℕ → ZMod p) (x : Tape p) :
    l.take (S.raw g x) = factor g l x := by
  apply word_ext (l.mem _) (graph_mem _ _ _)
  intro i hi
  have h : ∃ u ∈ S.leaves, u.Hit (l.a + i) := ⟨l, hl, Leaf.step hi⟩
  have he := S.apart h.choose_spec.1 hl h.choose_spec.2 (Leaf.step hi)
  rw [Leaf.take_at _ _ hi, raw, dite_eq_left h, he, Nat.add_sub_cancel_left]
  rfl

lemma raw_mem (S : Shell c) (g : ℕ → ZMod p) (x : Tape p) : S.raw g x ∈ words p S.n := by
  rw [in_words]
  intro i hi
  have h : ¬ ∃ l ∈ S.leaves, l.Hit i := by
    rintro ⟨l, hl, hh⟩
    exact hi.not_gt (hh.2.trans_le (leaf_all hl))
  simp [raw, h]

end Shell

/-- Equality of the raw check sums, on one specified portion. -/
def Hold (T S : Shell c) (g : ℕ → ZMod p) (t : Tape p) (W : Finset (Tape p)) (l : Leaf) :=
  Fixed W fun x => l.take (T.raw g x + S.raw g (t - x))

lemma Hold.duet_eq (h : Hold T S g t W l) (hl : l ∈ T.leaves)
    (hu : u ∈ S.leaves) (hv : l.Inside u) : Fixed W (duet g u l t) := by
  intro x hx y hy
  have hh := h x hx y hy
  simp only [Leaf.take_add, Shell.raw_take hl, ← hv.part (S.raw g _),
    Shell.raw_take hu] at hh
  exact hh

lemma Shell.leaves_width (S : Shell c) : ∑ l ∈ S.leaves, l.b = S.n := by
  let F (l : Leaf) := Finset.Ico l.a l.stop
  have he : S.leaves.biUnion F = range S.n := by
    ext i
    rw [mem_biUnion, mem_range]
    constructor
    · rintro ⟨l, hl, hh⟩
      exact (mem_Ico.mp hh).2.trans_le (in_leaves.mp hl).1.last
    · intro hi
      obtain ⟨l, hl, hh⟩ := covered hi
      exact ⟨l, hl, mem_Ico.mpr hh⟩
  have hd : (↑S.leaves : Set Leaf).PairwiseDisjoint F := by
    intro u hu v hv hne
    exact disjoint_left.mpr fun _ hl hh =>
      hne (S.apart hu hv (mem_Ico.mp hl) (mem_Ico.mp hh))
  have hh := congrArg Finset.card he
  rw [card_biUnion hd, card_range] at hh
  simpa [F, Leaf.stop] using hh

lemma aligned (h : T.n ≤ S.n) (hu : u ∈ S.leaves) (hl : l ∈ T.leaves) :
    Leaf.align T.b u l := by
  have hd := T.base.div S.base (Shell.mono h)
  exact ⟨Nat.dvd_sub (leaf_dvd hl).1 (hd.trans (leaf_dvd hu).1), (leaf_dvd hl).2⟩

lemma units (h : T.n ≤ S.n) (hm : S.n ≤ T.b * c.limit) :
    ∑ u ∈ S.leaves, u.b / T.b ≤ c.limit := by
  apply Nat.le_of_mul_le_mul_left _ T.bp
  rw [Finset.mul_sum]
  have he : ∑ u ∈ S.leaves, T.b * (u.b / T.b) = ∑ u ∈ S.leaves, u.b :=
    sum_congr rfl fun u hu => Nat.mul_div_cancel'
      ((T.base.div S.base (Shell.mono h)).trans (leaf_dvd hu).2)
  rw [he, S.leaves_width]
  exact hm

/-- Local prices multiply over disjoint upper blocks. Lower inputs need not
vary on the same positions: every varying coordinate need only lie in one
lower block with a fixed raw check sum. -/
theorem price (h : T.n ≤ S.n) (hm : S.n ≤ T.b * c.limit) (hc : Curve c.limit g) (hp : 2 < p)
    (hx : W ⊆ words p T.n)
    (hv : ∀ x ∈ W, ∀ y ∈ W, ∀ i < T.n, x i ≠ y i →
      ∃ l ∈ T.leaves, l.Hit i ∧ Hold T S g t W l) :
    W.card ≤ 2 ^ c.limit := by
  let L := T.leaves.filter (Hold T S g t W)
  have he (u) (hu : u ∈ S.leaves) : (W.image u.take).card ≤ 2 ^ (u.b / T.b) := by
    have hd := (T.base.dyad.dvd S.base.dyad (Shell.mono h)).trans (leaf_dvd hu).2
    have hr : u.b / T.b ≤ c.limit :=
      (single_le_sum (f := fun u : Leaf => u.b / T.b)
        (fun _ _ => Nat.zero_le _) hu).trans (units h hm)
    apply hc.price (S := L) (t := t) hp T.base.dyad (Nat.mul_div_cancel' hd) hr
      (in_leaves.mp hu).1.pos (T.apart.subset (filter_subset _ _))
      (fun _ hl _ => aligned h hu (mem_filter.mp hl).1)
    · intro x ex y ey i hi hne
      have hi' : i < T.n := lt_of_not_ge fun hh =>
        hne ((in_words.mp (hx ex) _ hh).trans (in_words.mp (hx ey) _ hh).symm)
      obtain ⟨l, hl, hh, hh'⟩ := hv _ ex _ ey _ hi' hne
      exact ⟨l, mem_filter.mpr ⟨hl, hh'⟩, refines h hl hu hh hi, hh⟩
    · intro l hl hh
      obtain ⟨hl, hh'⟩ := mem_filter.mp hl
      exact hh'.duet_eq hl hu hh
  have h' : W.card ≤ ∏ u ∈ S.leaves, 2 ^ (u.b / T.b) := by
    apply count_charge (f := Leaf.take) he
    intro x ex y ey hh
    apply word_ext (hx ex) (hx ey)
    intro i hi
    obtain ⟨u, hu, hh'⟩ := covered (hi.trans_le h)
    exact Leaf.take_ext.mp (hh _ hu) i hh'
  rw [prod_pow_eq_pow_sum] at h'
  exact h'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (units h hm))

end Erdos749.Canopy
