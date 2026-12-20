import Erdos749.MosaicAnchor

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! The at most two vertices outside the first reflected piece
either belong to a short list or they form one fresh pair at a
centre already determined by the old piece. -/

open Quint
variable {X Y S T A U B : V} {n i j m R : ℕ}

def menu (X : V) := avoid (values X) X

lemma count_values (hx : X.card ≤ 10) : (values X).card ≤ 100 :=
  (card_image₂_le _ _ _).trans (Nat.mul_le_mul hx hx)

lemma count_menu (hx : X.card ≤ 10) : (menu X).card ≤ 1110 := by
  have he := count_values hx
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hx
      ((card_image₂_le _ _ _).trans (Nat.mul_le_mul he hx)))) (card_image_le.trans he))

lemma known_sum (hs : Sym n U) (hu : U ⊆ X ∪ Y) (hz : 8 ≤ U.card)
    (hy : Y.card ≤ 2) : n ∈ values X := by
  by_contra hn
  have he : U ⊆ Y ∪ Y.image (n - ·) := by
    intro i hi
    obtain ⟨hb,hg⟩ := hs i hi
    rcases mem_union.mp (hu hi) with h|h
    · rcases mem_union.mp (hu hg) with hm|hm
      · exact (hn (mem_image₂.mpr ⟨_,h,_,hm,Nat.add_sub_of_le hb⟩)).elim
      exact mem_union_right _ (mem_image.mpr ⟨_,hm,Nat.sub_sub_self hb⟩)
    exact mem_union_left _ h
  have hh := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add hy (card_image_le.trans hy)))
  omega

def spare (X Y : V) := ∃ n ∈ values X, Quint.Even n Y ∧ Y.card = 2

lemma listed (h : cover (X ∪ Y)) (hy : Y.card ≤ 2) :
    Y ⊆ menu X ∨ spare X Y := by
  by_cases hh : Y ⊆ menu X
  · exact Or.inl hh
  obtain ⟨i,hi,hg⟩ := not_subset.mp hh
  obtain ⟨U,hu,h₁,h₂,n,hn⟩ := h i (mem_union_right _ hi)
  have he := known_sum hn hu h₂ hy
  obtain ⟨hb,hq⟩ := hn i h₁
  have hd := away_diag hg he
  have hf : n-i ∈ Y := (mem_union.mp (hu hq)).resolve_left
    (fun g => away_sum hg he g (Nat.add_sub_of_le hb))
  have hk : ({i,n-i}:V).card = 2 := by simp [show i ≠ n-i by omega]
  have hs : ({i,n-i}:V) = Y := eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.mpr hf)) (by omega)
  right
  refine ⟨n,he,?_,by rw [← hs,hk]⟩
  rw [← hs]
  constructor
  · intro j hj
    simp only [mem_insert,mem_singleton] at hj ⊢
    omega
  · intro j hj
    simp only [mem_insert,mem_singleton] at hj
    omega

lemma solo {a : Coin} {B : Finset V} (h : ∀ F ∈ B, Quint.Even n F ∧ F.card = 2) :
    ∑ F ∈ B, wt a F ≤ a.total n := by
  apply le_trans _ (Octa.first a n).le
  unfold Marked.elem
  refine sum_le_sum_of_injOn (orbits n) ?_ ?_ ?_ ?_
  · intro F hF G hG he
    exact (h F hF).1.describe.2.trans ((congrArg (ends n) he).trans (h G hG).1.describe.2.symm)
  · refine image_subset_iff.mpr fun F hF => mem_powersetCard.mpr ⟨(h F hF).1.describe.1,?_⟩
    have := (h F hF).1.size
    have := (h F hF).2
    omega
  · intro F hF
    conv_lhs => rw [(h F hF).1.describe.2]
    exact (ends_prod (h F hF).1.describe.1 a.p).le
  · exact fun _ _ _ => prod_nonneg fun _ _ => a.prob_pos _ _

end Erdos749.Moment.Mosaic
