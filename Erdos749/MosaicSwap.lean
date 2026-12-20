import Erdos749.MosaicClean

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
Adding up to two vertices U changes the impact of a second
pair V only through old sums involving U, or new crosses U+V
landing on an old sum. Each list has a *quadratic* budget.
-/

open Localize
variable {X Y S T U : V} {n i j m R L : ℕ}

def ties (U Y : V) := image₂ (· + ·) U Y
def trouble (U Y : V) (n) := banned (ties U Y) Y n ∪ banned (values Y) U n

lemma untouched (hx : X ⊆ Y) (hy : Y ⊆ X ∪ U) (hm : m ∉ ties U Y) :
    r Y m = r X m := by
  apply le_antisymm _ (rmono hx m)
  rw [r,r,← Quint.reps_card,← Quint.reps_card]
  apply card_le_card
  intro i hi
  obtain ⟨hg,h₁,h₂⟩ := mem_filter.mp hi
  have := mem_range.mp hg
  exact mem_filter.mpr ⟨hg,(mem_union.mp (hy h₁)).resolve_right
      (fun h => hm (mem_image₂.mpr ⟨_,h,_,h₂,by omega⟩)),
    (mem_union.mp (hy h₂)).resolve_right (fun h => hm (mem_image₂.mpr ⟨_,h,_,h₁,by omega⟩))⟩

lemma swap_price (hx : X ⊆ Y) (hy : Y ⊆ X ∪ U) (hi : i ∈ slots n)
    (ht : i ∉ trouble U Y n) (hm : m ≠ n) :
    price (r X m) (r (extend n i X) m) = price (r Y m) (r (extend n i Y) m) := by
  have hf : i ∉ banned (ties U Y) Y n := fun h => ht (mem_union_left _ h)
  have hg : i ∉ banned (values Y) U n := fun h => ht (mem_union_right _ h)
  by_cases h : m ∈ ties U Y
  · rw [fresh_preserve hi hf h hm,fresh_preserve hi
      (show i ∉ banned (ties U Y) X n from fun g => hf (banned_mono _ hx _ g)) h hm]
    simp only [price,ite_true]
  rw [untouched hx hy h]
  by_cases hb : m ∈ values Y
  · have hh : m ∉ ties U (extend n i Y) := by
      intro he
      obtain ⟨j,hj,k,hk,rfl⟩ := mem_image₂.mp he
      obtain ⟨hu,hv⟩ := fresh_ends hi hg
      rcases mem_union.mp hk with f|f
      · exact h (mem_image₂.mpr ⟨_,hj,_,f,rfl⟩)
      simp only [duo,mem_insert,mem_singleton] at f
      rcases f with f|f
      · exact away_sum hu hb hj (by omega)
      exact away_sum hv hb hj (by omega)
    have h₁ : extend n i X ⊆ extend n i Y := union_subset_union hx (subset_refl _)
    have h₂ : extend n i Y ⊆ extend n i X ∪ U := by
      rw [extend,extend,union_right_comm]
      exact union_subset_union hy (subset_refl _)
    rw [untouched h₁ h₂ hh]
  have hc : m ∉ values X := fun g => hb (values_mono hx g)
  have he : r X m = 0 := Nat.eq_zero_of_not_pos fun g => hc (rpos g)
  have ha := fresh_new hc i n
  have hd := fresh_new hb i n
  rw [he,price,price,shade,shade,shade,
    ite_eq_left (by omega : r (extend n i X) m < 8),
    ite_eq_left (by omega : r (extend n i Y) m < 8),ite_eq_left (by decide : 0 < 8)]

lemma swap_impact (hx : X ⊆ Y) (hy : Y ⊆ X ∪ U) (hi : i ∈ slots n)
    (ht : i ∉ trouble U Y n) :
    impact X (extend n i X) n = impact Y (extend n i Y) n := by
  have hh : extend n i X ⊆ extend n i Y := union_subset_union hx (subset_refl _)
  rw [impact_prod (grow _ _ _) (values_mono hh),impact]
  exact prod_congr rfl fun _ hm => swap_price hx hy hi ht (mem_erase.mp hm).1

lemma trouble_size (hy : Y.card ≤ R) (hu : U.card ≤ 2) (n) :
    (trouble U Y n).card ≤ 32*(R+1)^2 := by
  have he : (ties U Y).card ≤ 2*R := (card_image₂_le _ _ _).trans (Nat.mul_le_mul hu hy)
  have hf : (values Y).card ≤ R*R := (card_image₂_le _ _ _).trans (Nat.mul_le_mul hy hy)
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (banned_size _ _ _) (banned_size _ _ _)).trans
  nlinarith [Nat.mul_le_mul he hy,Nat.mul_le_mul hf hu]

end Erdos749.Moment.Mosaic
