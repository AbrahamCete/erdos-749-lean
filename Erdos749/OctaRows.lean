import Erdos749.OctaSlices
import Erdos749.OctaGram

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! The all-crossing rows are paid by the summable fourth powers
of vertex probabilities, not by a sum over all possible centres. -/

variable {a : Coin} {X S : V} {σ u : ℝ}

def crosses (S X : V) := (four S).filter fun Y =>
  ∃ n, Sweep n X Y ∧ (orbits n X).card = 4

lemma cross_cost (a : Coin) (hX : X.card = 4) :
    ∑ Y ∈ crosses S X, wt a Y ≤ 4 * ∑ i ∈ S, a.p i ^ 4 := by
  have he (Y) : ∃ t : ℕ × ℕ, Y ∈ crosses S X →
      t ∈ X ×ˢ S ∧ Y = X.image (t.1+t.2 - ·) ∧ wt a Y ≤ a.p t.2 ^ 4 := by
    by_cases h : Y ∈ crosses S X
    · obtain ⟨hy,n,hn,ht⟩ := mem_filter.mp h
      obtain ⟨hY,hc⟩ := in_four.mp hy
      have hh := (hn.balanced.split hX.le hc).2.1
      obtain ⟨j,hj,hp⟩ := exists_max_image Y a.p (card_pos.mp (by omega))
      have hz := hn.reflected hX hh ht
      obtain ⟨i,hi,he⟩ := mem_image.mp (show j ∈ X.image (n - ·) from hz ▸ hj)
      obtain ⟨U,hu,_,hf⟩ := hn
      have h₀ := (mate hu (show i ∈ ends n U from hf ▸ mem_union_left _ hi)).1
      change n-i=j at he
      refine ⟨(i,j),fun _ => ⟨mem_product.mpr ⟨hi,hY hj⟩,?_,?_⟩⟩
      · change Y = X.image (i+j - ·)
        rwa [show i+j=n by omega]
      · change wt a Y ≤ a.p j ^ 4
        rw [← hh,← prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => a.pos _) hp
    · exact ⟨(0,0),fun hy => (h hy).elim⟩
  choose t ht using he
  calc
    _ ≤ ∑ r ∈ X ×ˢ S, a.p r.2 ^ 4 := by
      refine sum_le_sum_of_injOn t ?_ (image_subset_iff.mpr fun Y hY => (ht _ hY).1)
        (fun Y hY => (ht _ hY).2.2) (fun _ _ _ => by positivity)
      intro Y hy Z hz he
      have h := (ht Y hy).2.1
      rw [he] at h
      exact h.trans (ht Z hz).2.1.symm
    _ = _ := by simp only [sum_product,sum_const,nsmul_eq_mul,hX,Nat.cast_ofNat]

def neighbours (S X : V) := (four S).filter fun Y => Balanced (X ∪ Y)

lemma union_cost (a : Coin) (P Q : Finset V) :
    ∑ Y ∈ P ∪ Q, wt a Y ≤ ∑ Y ∈ P, wt a Y + ∑ Y ∈ Q, wt a Y := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => wt_pos a _)

lemma family_cost (a : Coin) (I : V) (P : ℕ → Finset V) :
    ∑ Y ∈ I.biUnion P, wt a Y ≤ ∑ n ∈ I, ∑ Y ∈ P n, wt a Y := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (union_cost a _ _).trans (add_le_add (le_refl _) ih)

lemma row_cost (hX : X.card = 4) (ha : ∀ i, a.p i ≤ σ) (hu : ∀ n, a.total n ≤ u) :
    ∑ Y ∈ neighbours S X, wt a Y ≤
      u^2/2 + 16*(σ^2*u) + 4*(∑ i ∈ S, a.p i ^ 4) := by
  let m := (∑ i ∈ X, i)/2
  have hs : neighbours S X ⊆ slice S X m 2 ∪ (few X).biUnion (fun n => slice S X n 3)
      ∪ crosses S X := by
    intro Y hy
    obtain ⟨hc,n,hn⟩ := mem_filter.mp hy
    change Sweep n X Y at hn
    obtain ⟨hl,hu'⟩ := hn.bins hX
    by_cases ht : (orbits n X).card = 4
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,n,hn,ht⟩)
    apply mem_union_left
    by_cases hz : (orbits n X).card = 2
    · have he : n=m := hn.determined hX hz
      exact mem_union_left _ (he ▸ mem_filter.mpr ⟨hc,hn,hz⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨n,hn.few hX (by omega),mem_filter.mpr ⟨hc,hn,by omega⟩⟩)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wt_pos a _)).trans ?_
  refine (union_cost a _ _).trans
    (add_le_add ?_ (cross_cost a hX))
  refine (union_cost a _ _).trans
    (add_le_add (closed_cost hX ha hu _) ?_)
  exact (family_cost a _ _).trans (partial_cost hX ha hu)

def Priced (a : Coin) (S : V) :=
  ∀ X ∈ four S, ∑ Y ∈ four S, edge a X Y ≤ if X.card = 4 then variance a X else 0

lemma priced (ha : ∀ i, a.p i ≤ σ) (hu : ∀ n, a.total n ≤ u) (hs : σ ≤ 1)
    (hh : u^2/2 + 16*(σ^2*u) + 4*(∑ i ∈ S, a.p i ^ 4) ≤ 2*(1-σ)^4) :
    Priced a S := by
  intro X hx
  by_cases hc : X.card = 4
  · have hb : (1-σ)^4 ≤ blank a X := by
      rw [← hc,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hs) (fun i _ =>
        sub_le_sub_left (ha i) _)
    have hl := (row_cost (S := S) hc ha hu).trans hh
    calc
      _ = wt a X * (∑ Y ∈ neighbours S X, wt a Y)/2 := by
        rw [neighbours,sum_filter,Finset.mul_sum,Finset.sum_div]
        exact sum_congr rfl fun Y _ => by simp [edge,mul_ite,ite_div]
      _ ≤ _ := by
        rw [ite_eq_left hc,variance]
        linarith only [mul_le_mul_of_nonneg_left (hl.trans
          (mul_le_mul_of_nonneg_left hb (by norm_num))) (wt_pos a X)]
  · rw [ite_eq_right hc]
    refine sum_nonpos fun Y hy => ?_
    have hn : ¬ Balanced (X ∪ Y) := fun h =>
      hc (h.split (in_four.mp hx).2 (in_four.mp hy).2).1
    simp [edge,hn]

end Erdos749.Moment.Octa
