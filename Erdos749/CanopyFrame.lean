import Erdos749.CanopyCensus

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}

/-- A common prefix that can be solved from the left, before using randomness. -/
structure Frame (T S : Shell c) (d a : ℕ) : Prop where
  le : T.n ≤ S.n
  close : S.n < T.n + 4*d
  tower : c.tower d
  base : S.b ≤ d
  stop : a ≤ T.n
  div : d ∣ a
  safe : d ≤ T.b ∨ a = 0 ∨ a+d ≤ T.n
  endgame : S.n ≤ a + 8*d

def Shell.before (S : Shell c) (a : ℕ) := S.leaves.filter fun l => l.a < a
def altered (T S : Shell c) (a : ℕ) := S.before a \ T.leaves

lemma before_iff : l ∈ S.before a ↔ l ∈ S.leaves ∧ l.a < a := mem_filter
lemma altered_iff : u ∈ altered T S a ↔ u ∈ S.before a ∧ u ∉ T.leaves := mem_sdiff

namespace Frame

lemma cut (h : Frame T S d a) : Cut S a := cut_at h.tower h.base h.div h.endgame
lemma below (h : Frame T S d a) : Cut T a :=
  cut_at h.tower ((Shell.mono h.le).trans h.base) h.div (h.le.trans h.endgame)

lemma small (h : Frame T S d a) (hu : u ∈ altered T S a) : d < u.b := by
  obtain ⟨hb, hn⟩ := altered_iff.mp hu
  obtain ⟨hl, ha⟩ := before_iff.mp hb
  have hh := aged (S := T) h.tower ha h.div (by have := h.safe; have := h.stop; omega)
  have he := absorbs hl (hh.mono h.le) (locate_hit h.tower.pos _) (in_leaves.mp hl).1.left
  have hne : locate d u.a ≠ u := fun eq => hn (already h.le hl (eq ▸ hh))
  exact he.strict hne

lemma change (h : Frame T S d a) (hu : u ∈ altered T S a) :
    ∃ s, d ≤ s ∧ Fuse c s u ∧ 2*T.n < 2*u.stop+17*s ∧ 2*u.stop+17*s ≤ 2*S.n := by
  obtain ⟨hb, hn⟩ := altered_iff.mp hu
  have hl := (before_iff.mp hb).1
  have hd := h.small hu
  rcases (in_leaves.mp hl).1 with ⟨-, -, he, -⟩ | ⟨s, hf, he⟩
  · have := h.base; omega
  have hs : d ≤ s := le_of_not_gt fun hs => hd.not_ge (hf.width.trans (hf.power.jump h.tower hs))
  exact ⟨s, hs, hf, lt_of_not_ge (fun he' => hn
    (already h.le hl (Or.inr ⟨_, hf, he'⟩))), he⟩

lemma grid (h : Frame T S d a) (hl : l ∈ T.leaves) (hv : l.Inside u)
    (hs : d ≤ s) (hf : Fuse c s u) (he : 2*u.stop + 17*s ≤ 2*S.n) :
    Leaf.align s u l := by
  have hi := (in_leaves.mp hl).1.left.2.trans_le hv.2
  have hh := mature hl hf.power hi hf.tip (Or.inr (by have := h.close; omega))
  obtain ⟨ha, hb⟩ := (in_leaves.mp hl).1.aligned hf.power hh
  exact ⟨Nat.dvd_sub ha hf.start, hb⟩

end Frame

def tick (s : ℕ) (u : Leaf) := 2*u.stop + 17*s

lemma Fuse.mark (hf : Fuse c s u) : s ∣ tick s u :=
  dvd_add (dvd_mul_of_dvd_right hf.tip _) (dvd_mul_left _ _)

lemma Fuse.distinct (hf : Fuse c s u) (hg : Fuse c j v) (hs : s < j) : tick s u ≠ tick j v := by
  intro he
  have hm : 2*s ∣ tick s u := he.symm ▸
    (hf.power.dyad.double.dvd hg.power.dyad (hf.power.dyad.twice hg.power.dyad hs)).trans hg.mark
  have hh : 2*s ∣ 17*s := (Nat.dvd_add_iff_right (Nat.mul_dvd_mul_left 2 hf.tip)).mpr hm
  have hh' : 2 ∣ 17 := (Nat.dvd_of_mul_dvd_mul_right hf.power.pos hh)
  omega

lemma Fuse.unique (hf : Fuse c s u) (hg : Fuse c j v) (he : tick s u = tick j v) :
    u = v := by
  have eq := le_antisymm (le_of_not_gt fun hh => hg.distinct hf hh he.symm)
    (le_of_not_gt fun hh => hf.distinct hg hh he)
  subst j
  unfold tick at he
  have he' : u.stop = v.stop := by omega
  have h1 : u.Hit (u.stop-1) := by
    have := hf.span.pos
    unfold Leaf.Hit Leaf.stop; omega
  have h2 : v.Hit (u.stop-1) := by
    rw [he']
    have := hg.span.pos
    unfold Leaf.Hit Leaf.stop; omega
  have hb := hf.span.same_start hg.span h1 h2
  have hh : u.b = v.b := by unfold Leaf.stop at he'; omega
  cases u; cases v; simp_all

lemma unit_distinct (hd : 0 < d) (hi : d ∣ i) (hj : d ∣ j) (hn : n < i)
    (he : (i-n-1)/d = (j-n-1)/d) : j ≤ i := by
  by_contra! h
  have hh := Orchard.gap hi hj h
  have hb : i - n - 1 + d ≤ j - n - 1 := by omega
  have hh' := Nat.div_le_div_right (c := d) hb
  rw [Nat.add_div_right _ hd, he] at hh'
  omega

theorem Frame.eight (h : Frame T S d a) : (altered T S a).card ≤ 8 := by
  choose! f hf using fun u hu => h.change (u := u) hu
  let t (u : Leaf) := tick (f u) u
  have hm (u : Leaf) (hu : u ∈ altered T S a) : d ∣ t u ∧ 2*T.n < t u ∧ t u ≤ 2*S.n := by
    obtain ⟨hd, he, hh⟩ := hf u hu
    exact ⟨(h.tower.div he.power hd).trans he.mark, hh⟩
  apply le_trans _ (card_range 8).le
  apply card_le_card_of_injOn (fun u => (t u - 2*T.n - 1) / d)
  · intro l hl
    have := (hm l hl).2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul h.tower.pos).mpr (by have := h.close; omega))
  · intro l hl u hu he
    obtain ⟨hl', hl'', -⟩ := hm l hl
    obtain ⟨hu', hu'', -⟩ := hm u hu
    exact (hf l hl).2.1.unique (hf u hu).2.1
      (le_antisymm (unit_distinct h.tower.pos hu' hl' hu'' he.symm)
        (unit_distinct h.tower.pos hl' hu' hl'' he))

end Erdos749.Canopy
