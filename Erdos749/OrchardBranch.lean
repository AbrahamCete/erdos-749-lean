import Erdos749.OrchardFront

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

def Stage.branches (S : Stage c) := S.tree.filter fun l => S.w ≤ l.b
def Stage.ground (S : Stage c) := (range (2 * S.u)).image fun i => Leaf.mk (S.half * i) S.half

lemma in_branches : l ∈ S.branches ↔ Done S l ∧ S.w ≤ l.b := by
  rw [Stage.branches, mem_filter, in_tree]

lemma enter_tree (h : Done S l) (hb : S.half ≤ l.b) :
    l ∈ S.branches ∪ S.ground := by
  apply mem_union.mpr
  rcases hb.eq_or_lt with he | he
  · right
    have hg : S.half ∣ l.a := he.symm ▸ h.bin.base
    obtain ⟨i, hi⟩ := hg
    have hj : S.half * i < S.half * (2 * S.u) := by
      have hh := h.last
      unfold Leaf.stop Stage.f at hh
      have he' : S.half * (2 * S.u) = S.w * S.u := by rw [← mul_assoc, mul_comm S.half, S.hw]
      have := h.bin.pos
      omega
    exact mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_of_mul_lt_mul_left hj), by
      cases l; simp_all⟩
  left
  exact in_branches.mpr ⟨h, S.hw ▸ S.dyH.twice h.bin.power he⟩

def child (x : Leaf × Bool) : Leaf :=
  ⟨x.1.a + if x.2 then x.1.b / 2 else 0, x.1.b / 2⟩

lemma child_prop (hl : l ∈ S.branches) (e : Bool) :
    Done S (child (l, e)) ∧ (child (l, e)).Inside l ∧ S.half ≤ (child (l, e)).b ∧
      2 * (child (l, e)).b = l.b ∧ (child (l, e)).b < l.b := by
  obtain ⟨h, hb⟩ := in_branches.mp hl
  obtain ⟨hd, he⟩ := h.bin.power.half (lt_of_lt_of_le S.w2 hb)
  have hdiv := (show l.b / 2 ∣ l.b from ⟨2, by omega⟩).trans h.bin.base
  have ha : Binary (child (l, e)) := by
    refine ⟨hd, ?_⟩
    cases e
    · simpa [child] using hdiv
    · exact dvd_add hdiv dvd_rfl
  have hv : (child (l, e)).Inside l := by
    cases e <;> simp only [child, Leaf.Inside, Leaf.stop, Bool.false_eq_true,
      ↓reduceIte] <;> omega
  have hw := S.hw
  have hh := S.w2
  exact ⟨h.down ha hv, hv, by unfold child; dsimp; omega, he, by unfold child; dsimp; omega⟩

lemma child_inj (S : Stage c) :
    Set.InjOn child ↑(S.branches ×ˢ (univ : Finset Bool)) := by
  rintro ⟨l, a⟩ hl ⟨u, b⟩ hu he
  have hl' := (mem_product.mp hl).1
  have hu' := (mem_product.mp hu).1
  obtain ⟨h, hv, -, hb, -⟩ := child_prop hl' a
  obtain ⟨-, hv', -, hb', -⟩ := child_prop hu' b
  rw [← he] at hv' hb'
  have hh : (child (l, a)).Hit (child (l, a)).a := ⟨le_rfl, Nat.lt_add_of_pos_right h.bin.pos⟩
  have h' := (in_branches.mp hl').1.bin.same (in_branches.mp hu').1.bin
    (hb.symm.trans hb') (hv.hit hh) (hv'.hit hh)
  change l = u at h'
  subst u
  have hl2 := S.w2.trans (in_branches.mp hl').2
  change 2 ≤ l.b at hl2
  have ha := congrArg Leaf.a he
  cases a <;> cases b <;> simp [child] at ha ⊢ <;> omega

/-- Count active leaves by subtracting every internal node from the bottom layer. -/
theorem front_count (S : Stage c) : S.front.card + S.branches.card ≤ 2 * S.u := by
  let V := (S.branches ×ˢ (univ : Finset Bool)).image child
  have hv : V.card = S.branches.card * 2 := by
    rw [show V = _ from rfl, card_image_iff.mpr (child_inj S), card_product]; simp
  have hd : Disjoint S.front V := by
    apply disjoint_left.mpr
    intro l hl hh
    obtain ⟨⟨u, a⟩, hu, rfl⟩ := mem_image.mp hh
    have hu' := (mem_product.mp hu).1
    have ha := child_prop hu' a
    have he := (in_front.mp hl).2 _ (in_branches.mp hu').1 ha.2.1
    exact ha.2.2.2.2.ne (congrArg Leaf.b he)
  have hu : S.front ∪ V ⊆ S.branches ∪ S.ground := by
    intro l hl
    rcases mem_union.mp hl with h | h
    · exact enter_tree (in_front.mp h).1 (front_min h)
    obtain ⟨⟨u, a⟩, hh, rfl⟩ := mem_image.mp h
    have ha := child_prop (mem_product.mp hh).1 a
    exact enter_tree ha.1 ha.2.2.1
  have hh := (card_le_card hu).trans (card_union_le _ _)
  have hg : S.ground.card ≤ 2 * S.u := card_image_le.trans (card_range _).le
  rw [card_union_of_disjoint hd, hv] at hh
  omega

end Erdos749.Orchard
