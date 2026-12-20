import Erdos749.OrchardDone

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

def Stage.tree (S : Stage c) : Finset Leaf :=
  (((range (S.f + 1)) ×ˢ (range (S.f + 1))).image
    (fun z => Leaf.mk z.1 z.2)).filter (Done S)

lemma in_tree : l ∈ S.tree ↔ Done S l := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have he := h.last
  unfold Leaf.stop at he
  exact mem_image.mpr ⟨(l.a, l.b), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
    mem_range.mpr (by dsimp; omega)⟩, rfl⟩

def Stage.front (S : Stage c) : Finset Leaf :=
  S.tree.filter fun l => ∀ u, Done S u → l.Inside u → l = u

lemma in_front : l ∈ S.front ↔ Done S l ∧ ∀ u, Done S u → l.Inside u → l = u := by
  rw [Stage.front, mem_filter, in_tree]

lemma top_of_done (h : Done S l) : ∃ u ∈ S.front, l.Inside u := by
  let V := S.tree.filter fun u => l.Inside u
  have hn : V.Nonempty := ⟨l, mem_filter.mpr ⟨in_tree.mpr h, l.self⟩⟩
  obtain ⟨u, hu, hm⟩ := V.exists_max_image Leaf.b hn
  obtain ⟨hd, hv⟩ := mem_filter.mp hu
  refine ⟨u, in_front.mpr ⟨in_tree.mp hd, ?_⟩, hv⟩
  intro v hd' hv'
  have hb := hm v (mem_filter.mpr ⟨in_tree.mpr hd', hv.trans hv'⟩)
  exact by_contra fun he => hb.not_gt (hv'.strict he)

lemma front_cover (hi : i < S.f) : ∃ l ∈ S.front, l.Hit i := by
  have hh := locate_fits S.dyH.pos hi S.hf
  obtain ⟨l, hl, hv⟩ := top_of_done (small_done (locate_binary S.dyH i) hh le_rfl)
  exact ⟨l, hl, hv.hit (locate_hit S.dyH.pos _)⟩

lemma front_min (hl : l ∈ S.front) : S.half ≤ l.b := by
  have h := (in_front.mp hl).1
  have hi : l.Hit l.a := ⟨le_rfl, Nat.lt_add_of_pos_right h.bin.pos⟩
  have hh := locate_fits S.dyH.pos (hi.2.trans_le h.last) S.hf
  have h' := small_done (locate_binary S.dyH l.a) hh le_rfl
  by_contra! hb
  have he := (in_front.mp hl).2 _ h' (h.bin.inside h'.bin hb.le hi (locate_hit S.dyH.pos _))
  exact hb.ne (congrArg Leaf.b he)

lemma Stage.front_apart (S : Stage c) : Apart S.front := by
  intro l hl u hu i hi hi'
  have hl' := in_front.mp hl
  have hu' := in_front.mp hu
  rcases le_total l.b u.b with h | h
  · exact hl'.2 _ hu'.1 (hl'.1.bin.inside hu'.1.bin h hi hi')
  · exact (hu'.2 _ hl'.1 (hu'.1.bin.inside hl'.1.bin h hi' hi)).symm

lemma front_dvd (hl : l ∈ S.front) : S.d ∣ l.b ∧ S.d ∣ l.a := by
  have hh := (in_front.mp hl).1.bin
  have hd := S.dh.trans (S.dyH.dvd hh.power (front_min hl))
  exact ⟨hd, hd.trans hh.base⟩

/-- Add one (possibly empty) final leaf. Empty tips are harmless and simplify
products indexing the shell. -/
def Stage.leaves (S : Stage c) := insert S.tip S.front

lemma in_leaves : l ∈ S.leaves ↔ l = S.tip ∨ l ∈ S.front := mem_insert

lemma Stage.tip_fresh (S : Stage c) : S.tip ∉ S.front := by
  intro h
  have hh := (in_front.mp h).1
  have := hh.last; have := hh.bin.pos
  simp only [Leaf.stop, tip] at *
  omega

lemma Stage.leaves_apart (S : Stage c) : Apart S.leaves := by
  have ha (l : Leaf) (hl : l ∈ S.front) (i : ℕ) (hi : l.Hit i) (hi' : S.tip.Hit i) :
      False := (hi.2.trans_le (in_front.mp hl).1.last).not_ge hi'.1
  intro l hl u hu i hi hj
  rcases in_leaves.mp hl with rfl | hl <;> rcases in_leaves.mp hu with rfl | hu
  · rfl
  · exact (ha _ hu _ hj hi).elim
  · exact (ha _ hl _ hi hj).elim
  exact S.front_apart hl hu hi hj

lemma leaves_cover (hi : i < S.n) : ∃ l ∈ S.leaves, l.Hit i := by
  rcases lt_or_ge i S.f with h | h
  · obtain ⟨l, hl, hv⟩ := front_cover h
    exact ⟨l, in_leaves.mpr (.inr hl), hv⟩
  exact ⟨S.tip, in_leaves.mpr (.inl rfl), h, hi⟩

lemma leaves_last (hl : l ∈ S.leaves) : l.stop ≤ S.n := by
  rcases in_leaves.mp hl with rfl | hl
  · exact le_rfl
  exact (in_front.mp hl).1.last.trans S.fn

lemma leaves_dvd (hl : l ∈ S.leaves) : S.d ∣ l.b ∧ S.d ∣ l.a := by
  rcases in_leaves.mp hl with rfl | hl
  · exact ⟨S.dt, S.dw.trans S.wf⟩
  exact front_dvd hl

lemma leaves_cut (hl : l ∈ S.leaves) : l.stop ≤ S.h ∨ S.h ≤ l.a := by
  rcases in_leaves.mp hl with rfl | hl
  · exact .inr S.hlt.le
  exact (in_front.mp hl).1.boundary

end Erdos749.Orchard
