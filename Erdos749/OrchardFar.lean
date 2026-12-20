import Erdos749.OrchardNear

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}

def Far (T S : Stage c) := T.n ≤ S.h

namespace Far

lemma lt (h : Far T S) : T.n < S.n := lt_of_le_of_lt h S.hn
lemma full (h : Far T S) : T.n < S.f := lt_of_le_of_lt h S.hlt
lemma short (h : Far T S) {l} (hl : l ∈ T.leaves) : ∃ u ∈ S.front, l.Inside u := by
  rcases in_leaves.mp hl with rfl | hl
  · obtain ⟨u, hu, hv⟩ := top_of_done (fill h.lt.le (T.fn.trans_lt h.full))
    exact ⟨u, hu, T.tip_fills.trans hv⟩
  exact inside_front h.lt.le hl

lemma ratio (h : S.half ≤ T.n) : S.n ≤ T.d * c.D := by
  have hw : S.w ≤ 4 * c.M * T.w := by
    have := S.hw; have := T.nbound
    nlinarith
  calc
    S.n ≤ 2 * c.M * S.w := S.nbound.le
    _ ≤ _ := Nat.mul_le_mul_left _ hw
    _ = _ := by unfold Size.D Stage.w; ring

lemma grid (h : Far T S) (hu : u ∈ S.front) (hl : l ∈ T.leaves) :
    Leaf.align T.d u l := by
  have hd := T.dy.dvd S.dy (d_le h.lt.le)
  exact ⟨Nat.dvd_sub (leaves_dvd hl).2 (hd.trans (front_dvd hu).2), (leaves_dvd hl).1⟩

lemma bound (h : Far T S) (hm : S.half ≤ T.n) :
    ∑ u ∈ S.front, u.b / T.d ≤ c.D := by
  apply Nat.le_of_mul_le_mul_left _ T.dy.pos
  rw [Finset.mul_sum]
  have he : ∑ u ∈ S.front, T.d * (u.b / T.d) = ∑ u ∈ S.front, u.b :=
    sum_congr rfl fun u hu => Nat.mul_div_cancel'
      ((T.dy.dvd S.dy (d_le h.lt.le)).trans (front_dvd hu).1)
  rw [he, S.front_width]
  exact S.fn.trans (ratio hm)

/-- Local prices multiply over disjoint upper blocks. Lower inputs need not
vary on the same positions: every varying coordinate need only lie in one
lower block with a fixed raw check sum. -/
theorem price (h : Far T S) (hm : S.half ≤ T.n) (hc : Curve c.D g) (hp : 2 < p)
    (hx : W ⊆ words p T.n)
    (hv : ∀ x ∈ W, ∀ y ∈ W, ∀ i < T.n, x i ≠ y i →
      ∃ l ∈ T.leaves, l.Hit i ∧ Hold T S g t W l) :
    W.card ≤ 2 ^ c.D := by
  let L := T.leaves.filter (Hold T S g t W)
  have he (u) (hu : u ∈ S.front) : (W.image u.take).card ≤ 2 ^ (u.b / T.d) := by
    have hd := (T.dy.dvd S.dy (d_le h.lt.le)).trans (front_dvd hu).1
    have hr : u.b / T.d ≤ c.D :=
      (single_le_sum (f := fun u : Leaf => u.b / T.d)
        (fun _ _ => Nat.zero_le _) hu).trans (h.bound hm)
    apply hc.price (S := L) (t := t) hp T.dy (Nat.mul_div_cancel' hd) hr
      (in_front.mp hu).1.bin.pos (T.leaves_apart.subset (filter_subset _ _))
      (fun _ hl _ => h.grid hu (mem_filter.mp hl).1)
    · intro x ex y ey i hi hne
      have hi' : i < T.n := lt_of_not_ge fun hh =>
        hne ((in_words.mp (hx ex) _ hh).trans (in_words.mp (hx ey) _ hh).symm)
      obtain ⟨l, hl, hh, hh'⟩ := hv _ ex _ ey _ hi' hne
      obtain ⟨v, h', hv'⟩ := h.short hl
      have eq := S.front_apart h' hu (hv'.hit hh) hi
      exact ⟨l, mem_filter.mpr ⟨hl, hh'⟩, eq ▸ hv', hh⟩
    · intro l hl hh
      obtain ⟨hl, hh'⟩ := mem_filter.mp hl
      exact hh'.duet_eq hl (in_leaves.mpr (.inr hu)) hh
  have h' : W.card ≤ ∏ u ∈ S.front, 2 ^ (u.b / T.d) := by
    apply count_charge (f := Leaf.take) he
    intro x ex y ey hh
    apply word_ext (hx ex) (hx ey)
    intro i hi
    obtain ⟨u, hu, hh'⟩ := front_cover (hi.trans h.full)
    exact Leaf.take_ext.mp (hh _ hu) i hh'
  rw [prod_pow_eq_pow_sum] at h'
  exact h'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (h.bound hm))

end Far

end Erdos749.Orchard
