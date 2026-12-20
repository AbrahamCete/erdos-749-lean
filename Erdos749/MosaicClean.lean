import Erdos749.MosaicImpact

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
At a prescribed target, fresh endpoints must not make new
sums. At a previously unused centre, two new endpoints alone can
generate at most four orientations. No restriction is needed at
other old centres: we charge their actual impact.
-/

open Localize
variable {X Y S T F : V} {n i j m R L : ℕ} {a : Coin} {δ σ : ℝ}

def avoid (T X : V) :=
  X ∪ image₂ (· - ·) T X ∪ T.image (· / 2)

def banned (T X : V) (n) := avoid T X ∪ (avoid T X).image (n - ·)

lemma banned_size (T X : V) (n) :
    (banned T X n).card ≤ 2*(X.card+T.card*X.card+T.card) := by
  have he : (avoid T X).card ≤ X.card+T.card*X.card+T.card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_image₂_le _ _ _) _)) card_image_le)
  exact (card_union_le _ _).trans
    ((Nat.add_le_add he (card_image_le.trans he)).trans (by omega))

lemma banned_mono (T : V) (h : X ⊆ Y) (n) : banned T X n ⊆ banned T Y n := by
  have hh : avoid T X ⊆ avoid T Y := by
    refine union_subset_union (union_subset_union h ?_) (subset_refl _)
    intro k hk
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_image₂.mp hk
    exact mem_image₂.mpr ⟨_,hi,_,h hj,rfl⟩
  exact union_subset_union hh (image_subset_image hh)

lemma away_old (h : i ∉ avoid T X) : i ∉ X :=
  fun hi => h (mem_union_left _ (mem_union_left _ hi))

lemma away_sum (h : i ∉ avoid T X) (hm : m ∈ T) (hx : j ∈ X) :
    i+j ≠ m := by
  intro g
  exact h (mem_union_left _ (mem_union_right _ (mem_image₂.mpr ⟨m,hm,j,hx,by omega⟩)))

lemma away_diag (h : i ∉ avoid T X) (hm : m ∈ T) : i+i ≠ m := by
  intro g
  exact h (mem_union_right _ (mem_image.mpr ⟨m,hm,by omega⟩))

lemma fresh_ends (hi : i ∈ slots n) (hb : i ∉ banned T X n) :
    i ∉ avoid T X ∧ n-i ∉ avoid T X := by
  have h := (slot n i).mp hi
  exact ⟨fun g => hb (mem_union_left _ g),
    fun g => hb (mem_union_right _ (mem_image.mpr ⟨_,g,by omega⟩))⟩

lemma fresh_missing (hi : i ∈ slots n) (hb : i ∉ banned T X n) :
    i ∉ hits n X := fun h => away_old (fresh_ends hi hb).1 (mem_filter.mp h).2.1

lemma fresh_preserve (hi : i ∈ slots n) (hb : i ∉ banned T X n)
    (hm : m ∈ T) (hg : m ≠ n) : r (extend n i X) m = r X m := by
  obtain ⟨hu,hv⟩ := fresh_ends hi hb
  have hs := (slot n i).mp hi
  apply le_antisymm _ (rmono (grow X n i) _)
  rw [r,r,← Quint.reps_card,← Quint.reps_card]
  apply card_le_card
  intro j hj
  obtain ⟨hj,h₁,h₂⟩ := mem_filter.mp hj
  have h₃ := mem_range.mp hj
  simp only [extend,duo,mem_union,mem_insert,mem_singleton] at h₁ h₂
  apply mem_filter.mpr
  refine ⟨hj,?_⟩
  have h₄ := away_diag hu hm
  have h₅ := away_diag hv hm
  have h₆ := fun {x} (hx : x ∈ X) => away_sum hu hm hx
  have h₇ := fun {x} (hx : x ∈ X) => away_sum hv hm hx
  rcases h₁ with f|f|f <;> rcases h₂ with g|g|g
  · exact ⟨f,g⟩
  · exact (h₆ f (by omega)).elim
  · exact (h₇ f (by omega)).elim
  · exact (h₆ g (by omega)).elim
  · omega
  · omega
  · exact (h₇ g (by omega)).elim
  · omega
  · omega

lemma fresh_new (hm : m ∉ values X) (i n : ℕ) :
    r (extend n i X) m ≤ 4 := by
  let D := duo n i
  have hh : D.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have he : Quint.reps m (extend n i X) ⊆ D ∪ D.image (m - ·) := by
    intro j hj
    obtain ⟨hj,h₁,h₂⟩ := mem_filter.mp hj
    have := mem_range.mp hj
    rcases mem_union.mp h₁ with h₁|h₁
    · rcases mem_union.mp h₂ with h₂|h₂
      · exact (hm (mem_image₂.mpr ⟨_,h₁,_,h₂,by omega⟩)).elim
      exact mem_union_right _ (mem_image.mpr ⟨_,h₂,by omega⟩)
    exact mem_union_left _ h₁
  rw [r,← Quint.reps_card]
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add hh (card_image_le.trans hh)))

lemma fresh_targets (hn : n ∉ T) (hi : i ∈ slots n) (hb : i ∉ banned T X n) :
    stable T X (extend n i X) ∧ ∀ m ∈ T, r (extend n i X) m = r X m := by
  have he (m) (hm : m ∈ T) := fresh_preserve hi hb hm
    (show m ≠ n from fun g => hn (g ▸ hm))
  exact ⟨fun m hm => hits_grown (grow X n i) (he m hm).symm,he⟩

end Erdos749.Moment.Mosaic
