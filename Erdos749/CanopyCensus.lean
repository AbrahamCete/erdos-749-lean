import Erdos749.CanopyLeaves

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}

lemma cannot_extend (hl : l ∈ S.leaves) (hf : Fuse c s l) (h : l.b < c.H*s) :
    S.n < l.stop + 10*s := by
  by_contra! hh
  let v : Leaf := ⟨l.a, l.b+s⟩
  have hp := hf.power.pos
  have hv : Fuse c s v := ⟨hf.power, hf.base, dvd_add hf.step dvd_rfl,
    hf.wide.trans_le (Nat.le_add_right _ _),
    Orchard.gap hf.step (dvd_mul_left _ _) h⟩
  have hr : Ready S v := by
    refine Or.inr ⟨s, hv, ?_⟩
    simp only [Leaf.stop, v] at *
    omega
  have hi : l.Inside v := ⟨le_rfl, by simp [v, Leaf.stop, ← add_assoc]⟩
  have he : l.b = l.b+s := congrArg Leaf.b ((in_leaves.mp hl).2 _ hr hi)
  omega

lemma cannot_wait (hl : l ∈ S.leaves) (hd : c.tower l.b) (ha : l.b ∣ l.a) :
    S.n < l.stop + 10*l.b := by
  by_contra! hh
  let d := l.b
  let A := (locate (c.H*d) l.a).a
  have hx := locate_hit hd.up.pos l.a
  have hb : A ≤ l.a := hx.1
  have hd' : c.H*d ∣ A := dvd_mul_right _ _
  have ha' : d ∣ A := (dvd_mul_left _ _).trans hd'
  have he : l.a + d ≤ A + c.H*d :=
    Orchard.gap ha (dvd_add ha' (dvd_mul_left _ _)) hx.2
  have hp : 0 < d := hd.pos
  let w := if A = l.a then 2*d else l.a - A + d
  let v : Leaf := ⟨A, w⟩
  have hw : d ∣ w ∧ d < w ∧ w ≤ c.H*d := by
    unfold w
    split
    · exact ⟨dvd_mul_left _ _, by omega, Nat.mul_le_mul_right _ (by have := c.high; omega)⟩
    · exact ⟨dvd_add (Nat.dvd_sub ha ha') dvd_rfl, by omega, by omega⟩
  have hv : Fuse c d v := ⟨hd, hd', hw.1, hw.2.1, hw.2.2⟩
  have hx' : l.stop ≤ v.stop ∧ v.stop ≤ l.stop + d := by
    change l.a + d ≤ A + w ∧ A + w ≤ l.a + d + d
    unfold w; split <;> omega
  have hr : Ready S v := Or.inr ⟨d, hv, by change S.n ≥ l.stop + 10*d at hh; omega⟩
  have hi : l.Inside v := ⟨hb, hx'.1⟩
  exact hv.wide.ne (congrArg Leaf.b ((in_leaves.mp hl).2 _ hr hi))

lemma recent (hl : l ∈ S.leaves) :
    ∃ d ∈ S.levels, d ≤ l.b ∧ S.n < l.stop + 10*d := by
  have whole (hd : c.tower l.b) (ha : l.b ∣ l.a) :
      ∃ d ∈ S.levels, d ≤ l.b ∧ S.n < l.stop + 10*d := by
    have := leaf_all hl
    unfold Leaf.stop at this
    exact ⟨l.b, Shell.in_levels hd (leaf_min hl) (by omega), le_rfl, cannot_wait hl hd ha⟩
  rcases leaf_case hl with ⟨hd, ha⟩ | ⟨s, hs, hf, -⟩
  · exact whole hd ha
  rcases hf.width.eq_or_lt with he | he
  · exact whole (he.symm ▸ hf.power.up) (he.symm ▸ hf.base)
  · exact ⟨s, hs, hf.wide.le, cannot_extend hl hf he⟩

lemma stop_gap (hl : l ∈ S.leaves) (hu : u ∈ S.leaves)
    (hne : l ≠ u) (he : l.stop ≤ u.stop) : l.stop ≤ u.a := by
  by_contra! ha
  rcases le_total l.a u.a with h | h
  · exact hne (S.apart hl hu ⟨h, ha⟩ (in_leaves.mp hu).1.left)
  · have hh := (in_leaves.mp hl).1.left
    exact hne (S.apart hl hu hh ⟨h, hh.2.trans_le he⟩)

def fresh (S : Shell c) (d : ℕ) :=
  S.leaves.filter fun l => d ≤ l.b ∧ S.n < l.stop + 10*d

lemma fresh_slot (hl : l ∈ fresh S d) (hu : u ∈ fresh S d)
    (hne : l ≠ u) (he : l.stop ≤ u.stop) (hd : 0 < d) :
    (S.n-u.stop)/d < (S.n-l.stop)/d := by
  obtain ⟨hl, -⟩ := mem_filter.mp hl
  obtain ⟨hu, h, -⟩ := mem_filter.mp hu
  have := stop_gap hl hu hne he
  have := leaf_all hu
  have hb : S.n - u.stop + d ≤ S.n - l.stop := by unfold Leaf.stop at *; omega
  have hh := Nat.div_le_div_right (c := d) hb
  rwa [Nat.add_div_right _ hd] at hh

lemma fresh_count (S : Shell c) (hd : 0 < d) : (fresh S d).card ≤ 10 := by
  apply le_trans _ (card_range 10).le
  apply card_le_card_of_injOn (fun l => (S.n-l.stop)/d)
  · intro l hl
    have hh := (mem_filter.mp hl).2.2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
  · intro l hl u hu he
    by_contra hn
    rcases le_total l.stop u.stop with h | h
    · exact (fresh_slot hl hu hn h hd).ne he.symm
    · exact (fresh_slot hu hl (Ne.symm hn) h hd).ne he

def Config.leaves (c : Config) := (c.D + 3) * 10

theorem Shell.census (S : Shell c) : S.leaves.card ≤ c.leaves := by
  have hh : S.leaves ⊆ S.levels.biUnion (fresh S) := by
    intro l hl
    obtain ⟨d, hd, he⟩ := recent hl
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hl, he⟩⟩
  apply (card_le_card hh).trans
  exact (card_biUnion_le_card_mul _ _ _ (fun _ hd => fresh_count S
    (Shell.level hd).1.pos)).trans (Nat.mul_le_mul_right _ S.num_levels)

end Erdos749.Canopy
