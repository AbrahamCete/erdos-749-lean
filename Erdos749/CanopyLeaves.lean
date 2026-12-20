import Erdos749.CanopyLaminar

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}

def Shell.tree (S : Shell c) : Finset Leaf :=
  (((range (S.n + 1)) ×ˢ (range (S.n + 1))).image
    (fun z => Leaf.mk z.1 z.2)).filter (Ready S)

lemma ripe : l ∈ S.tree ↔ Ready S l := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have he := h.last
  unfold Leaf.stop at he
  exact mem_image.mpr ⟨(l.a, l.b), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
    mem_range.mpr (by dsimp; omega)⟩, rfl⟩

def Shell.leaves (S : Shell c) : Finset Leaf :=
  S.tree.filter fun l => ∀ u, Ready S u → l.Inside u → l = u

lemma in_leaves : l ∈ S.leaves ↔ Ready S l ∧ ∀ u, Ready S u → l.Inside u → l = u := by
  rw [Shell.leaves, mem_filter, ripe]

lemma ascend (h : Ready S l) : ∃ u ∈ S.leaves, l.Inside u := by
  let V := S.tree.filter fun u => l.Inside u
  have hn : V.Nonempty := ⟨l, mem_filter.mpr ⟨ripe.mpr h, l.self⟩⟩
  obtain ⟨u, hu, hm⟩ := V.exists_max_image Leaf.b hn
  obtain ⟨hd, hv⟩ := mem_filter.mp hu
  refine ⟨u, in_leaves.mpr ⟨ripe.mp hd, ?_⟩, hv⟩
  intro v hd' hv'
  have hb := hm v (mem_filter.mpr ⟨ripe.mpr hd', hv.trans hv'⟩)
  exact by_contra fun he => hb.not_gt (hv'.strict he)

lemma covered (hi : i < S.n) : ∃ l ∈ S.leaves, l.Hit i := by
  have hh := locate_fits S.bp hi S.divides
  have hr : Ready S (locate S.b i) :=
    Or.inl ⟨S.base, dvd_mul_right _ _, le_rfl, hh⟩
  obtain ⟨l, hl, hv⟩ := ascend hr
  exact ⟨l, hl, hv.hit (locate_hit S.bp _)⟩

lemma Shell.apart (S : Shell c) : Apart S.leaves := by
  intro l hl u hu i hi hi'
  have hl' := in_leaves.mp hl
  have hu' := in_leaves.mp hu
  rcases hl'.1.comparable hu'.1 hi hi' with h | h
  · exact hl'.2 _ hu'.1 h
  · exact (hu'.2 _ hl'.1 h).symm

lemma absorbs (hu : u ∈ S.leaves) (hl : Ready S l) (hi : l.Hit i) (hj : u.Hit i) :
    l.Inside u := by
  have hh := in_leaves.mp hu
  rcases hl.comparable hh.1 hi hj with h | h
  · exact h
  · rw [hh.2 _ hl h]; exact l.self

lemma refines (hle : T.n ≤ S.n) (hl : l ∈ T.leaves)
    (hu : u ∈ S.leaves) (hi : l.Hit i) (hj : u.Hit i) : l.Inside u :=
  absorbs hu ((in_leaves.mp hl).1.mono hle) hi hj

lemma already (hle : T.n ≤ S.n) (hu : u ∈ S.leaves) (hr : Ready T u) : u ∈ T.leaves :=
  in_leaves.mpr ⟨hr, fun _ hv => (in_leaves.mp hu).2 _ (hv.mono hle)⟩

lemma leaf_min (hl : l ∈ S.leaves) : S.b ≤ l.b := by
  have h := (in_leaves.mp hl).1
  have hh := locate_fits S.bp (h.left.2.trans_le h.last) S.divides
  have hr : Ready S (locate S.b l.a) :=
    Or.inl ⟨S.base, dvd_mul_right _ _, le_rfl, hh⟩
  exact (absorbs hl hr (locate_hit S.bp _) h.left).length

lemma leaf_dvd (hl : l ∈ S.leaves) : S.b ∣ l.a ∧ S.b ∣ l.b :=
  (in_leaves.mp hl).1.aligned S.base (leaf_min hl)

lemma leaf_all (hl : l ∈ S.leaves) : l.stop ≤ S.n := (in_leaves.mp hl).1.last

lemma aged (hd : c.tower d) (hi : i < a) (ha : d ∣ a)
    (h : d ≤ S.b ∧ a ≤ S.n ∨ a+d ≤ S.n) : Ready S (locate d i) := by
  have hv := locate_fits hd.pos hi ha
  have hh : a ≤ S.n := by omega
  by_cases hb : d ≤ S.b
  · exact Or.inl ⟨hd, dvd_mul_right _ _, hb, hv.trans hh⟩
  obtain ⟨s, hs, he⟩ := hd.down (by have := S.bp; omega)
  have he' : 32*s ≤ d := (Nat.mul_le_mul_right _ c.high).trans he.ge
  have hf : Fuse c s (locate d i) := by
    refine ⟨hs, by rw [← he]; exact dvd_mul_right _ _, ?_, ?_, he.le⟩
    · change s ∣ d
      rw [he]; exact dvd_mul_left _ _
    · change s < d
      have := hs.pos; omega
  exact Or.inr ⟨_, hf, by omega⟩

lemma mature (hl : l ∈ S.leaves) (hd : c.tower d) (hi : l.a < a) (ha : d ∣ a)
    (h : d ≤ S.b ∧ a ≤ S.n ∨ a+d ≤ S.n) : d ≤ l.b :=
  (absorbs hl (aged hd hi ha h) (locate_hit hd.pos _) (in_leaves.mp hl).1.left).length

lemma leaf_case (hl : l ∈ S.leaves) :
    (c.tower l.b ∧ l.b ∣ l.a) ∨ ∃ s ∈ S.levels, Fuse c s l ∧ 2*l.stop + 17*s ≤ 2*S.n := by
  have hr := (in_leaves.mp hl).1
  rcases hr with ⟨hh, ha, -⟩ | ⟨s, hf, he⟩
  · exact Or.inl ⟨hh, ha⟩
  rcases le_or_gt S.b s with hs | hs
  · exact Or.inr ⟨s, Shell.in_levels hf.power hs (by omega), hf, he⟩
  have hh : l.b = S.b :=
    le_antisymm (hf.width.trans (hf.power.jump S.base hs)) (leaf_min hl)
  exact Or.inl ⟨hh.symm ▸ S.base, hh.symm ▸ (leaf_dvd hl).1⟩

def Cut (S : Shell c) (a : ℕ) := ∀ l ∈ S.leaves, l.a < a → l.stop ≤ a

lemma cut_at (hd : c.tower d) (hb : S.b ≤ d) (hh : d ∣ a) (hn : S.n ≤ a + 8*d) :
    Cut S a := fun _ hl => (in_leaves.mp hl).1.crosses hd hb hh hn

lemma Cut.after (hc : Cut S a) (hl : l ∈ S.leaves) (hi : l.Hit i) (ha : a ≤ i) :
    a ≤ l.a := le_of_not_gt fun h => (hi.2.trans_le (hc _ hl h)).not_ge ha

end Erdos749.Canopy
