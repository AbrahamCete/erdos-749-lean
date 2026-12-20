import Erdos749.OrchardTwig

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {U : Finset Leaf} {A B C I : Type}

lemma bind {W : Finset A} {f : A → B} {g : A → C}
    (h : (W.image f).card ≤ a)
    (ht : ∀ V ⊆ W, Fixed V f → (V.image g).card ≤ b) :
    (W.image g).card ≤ a * b := by
  let V (y : B) := W.filter fun x => f x = y
  have hw : W.image g ⊆ (W.image f).biUnion fun y => (V y).image g := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨f x, mem_image_of_mem _ hx, mem_image_of_mem _
      (mem_filter.mpr ⟨hx, rfl⟩)⟩
  apply (card_le_card hw).trans
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  exact card_biUnion_le_card_mul _ _ _ fun y _ => ht (V y) (filter_subset _ _)
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

lemma charge {W : Finset A} {f : I → A → B} {g : A → C} {P : Finset I}
    {w : I → ℕ} (h : ∀ i ∈ P, (W.image (f i)).card ≤ w i)
    (he : ∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ P, f i x = f i y) → g x = g y) :
    (W.image g).card ≤ ∏ i ∈ P, w i := by
  induction P using Finset.induction_on generalizing W with
  | empty =>
    rw [prod_empty]
    exact Fixed.one fun x hx y hy => he x hx y hy (by simp)
  | @insert i P hi ih =>
    rw [prod_insert hi]
    apply bind (h i (mem_insert_self _ _))
    intro V hv hf
    apply ih
    · exact fun j hj => (card_le_card (image_mono _ hv)).trans (h j (mem_insert_of_mem hj))
    · intro x hx y hy hh
      apply he x (hv hx) y (hv hy)
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hf x hx y hy
      · exact hh _ hj

lemma count_bind {W : Finset A} {f : A → B} (h : (W.image f).card ≤ a)
    (ht : ∀ V ⊆ W, Fixed V f → V.card ≤ b) : W.card ≤ a * b := by
  simpa only [image_id] using bind (g := id) h
    (fun V hv hf => by simpa only [image_id] using ht V hv hf)

lemma count_charge {W : Finset A} {f : I → A → B} {P : Finset I}
    {w : I → ℕ} (h : ∀ i ∈ P, (W.image (f i)).card ≤ w i)
    (he : ∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ P, f i x = f i y) → x = y) :
    W.card ≤ ∏ i ∈ P, w i := by
  simpa only [image_id] using charge (g := id) h he

lemma Near.twig_sum (h : Near T S) (hu : U ⊆ S.front) :
    ∑ u ∈ U, (twigs T S u).card ≤ 2 := by
  have hd : (↑U : Set Leaf).PairwiseDisjoint (twigs T S) := by
    intro u hu' v hv' hne
    refine disjoint_left.mpr ?_
    intro l hl hh
    obtain ⟨hl, hl'⟩ := in_twigs.mp hl
    have hi : l.Hit l.a := ⟨le_rfl, Nat.lt_add_of_pos_right (in_welds.mp hl).1.bin.pos⟩
    exact hne (S.front_apart (hu hu') (hu hv') (hl'.hit hi) ((in_twigs.mp hh).2.hit hi))
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans h.weld_count
  intro l hl
  obtain ⟨_, -, hh⟩ := mem_biUnion.mp hl
  exact (in_twigs.mp hh).1

lemma Stage.front_width (S : Stage c) : ∑ l ∈ S.front, l.b = S.f := by
  let F (l : Leaf) := Finset.Ico l.a l.stop
  have he : S.front.biUnion F = range S.f := by
    ext i
    rw [mem_biUnion, mem_range]
    constructor
    · rintro ⟨l, hl, hh⟩
      exact (mem_Ico.mp hh).2.trans_le (in_front.mp hl).1.last
    · intro hi
      obtain ⟨l, hl, hh⟩ := front_cover hi
      exact ⟨l, hl, mem_Ico.mpr hh⟩
  have hd : (↑S.front : Set Leaf).PairwiseDisjoint F := by
    intro u hu v hv hne
    exact disjoint_left.mpr fun _ hl hh =>
      hne (S.front_apart hu hv (mem_Ico.mp hl) (mem_Ico.mp hh))
  have hh := congrArg Finset.card he
  rw [card_biUnion hd, card_range] at hh
  simpa [F, Leaf.stop] using hh

lemma Stage.leaves_width (S : Stage c) : ∑ l ∈ S.leaves, l.b = S.n := by
  rw [leaves, sum_insert S.tip_fresh, S.front_width, n, add_comm]; rfl

end Erdos749.Orchard
