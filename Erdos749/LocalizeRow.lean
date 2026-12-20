import Erdos749.OctaBarrier

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! The cap/coverage multipliers have degree at most three before
squaring. Forcing a hit therefore changes the 4-by-4 cut of the
degree-eight perturbation into a 5-by-3 cut. The latter is small. -/

variable {a : Coin} {X Y S T : V} {n : ℕ} {σ : ℝ}

def three (S : V) := S.powerset.filter fun X => X.card ≤ 3

lemma in_three : X ∈ three S ↔ X ⊆ S ∧ X.card ≤ 3 := by simp [three]

lemma five_split (h : Balanced (X ∪ Y)) (hx : X.card ≤ 5) (hy : Y.card ≤ 3) :
    X.card = 5 ∧ Y.card = 3 ∧ Disjoint X Y := by
  have hh := h.card
  have hc := card_union_le X Y
  rw [← card_union_eq_card_add_card]
  omega

def part (S X : V) (n t : ℕ) :=
  (three S).filter fun Y => Sweep n X Y ∧ (orbits n X).card = t

lemma part_cost (hX : X.card = 5) (ha : ∀ i, a.p i ≤ σ)
    (hu : ∀ n, a.total n ≤ 2) (hs : σ ≤ 1) (n : ℕ) :
    ∑ Y ∈ part S X n 3 ∪ part S X n 4, wt a Y ≤ 3*σ := by
  have hp := (a.pos 0).trans (ha 0)
  have hd : ∀ Y ∈ three S, Sweep n X Y → Disjoint X Y := fun _ hy hn =>
    (five_split hn.balanced hX.le (in_three.mp hy).2).2.2
  have h1 := generic_cost hX hd ha hp 3
  have h2 := generic_cost hX hd ha hp 4
  have h0 : Marked.elem (a.prob n) (slots n) 0 = 1 := by simp [Marked.elem]
  norm_num [Octa.first,h0] at h1 h2
  apply (union_cost a _ _).trans
  unfold part
  have hc : σ^3 ≤ σ := pow_le_of_le_one hp hs (by decide)
  linarith only [h1,h2,hc,mul_le_mul_of_nonneg_left (hu n) hp]

theorem five_cost (hX : X.card = 5) (ha : ∀ i, a.p i ≤ σ)
    (hu : ∀ n, a.total n ≤ 2) (hs : σ ≤ 1) :
    ∑ Y ∈ three S with Balanced (X ∪ Y), wt a Y ≤ 75 * σ := by
  have hi : ((three S).filter fun Y => Balanced (X ∪ Y)) ⊆
      (few X).biUnion (fun n => part S X n 3 ∪ part S X n 4) := by
    intro Y hy
    obtain ⟨hy,n,hn⟩ := mem_filter.mp hy
    change Sweep n X Y at hn
    have hh : 3 ≤ (orbits n X).card ∧ (orbits n X).card ≤ 4 := by
      obtain ⟨U,hu,hc,he⟩ := hn
      have hh' : X ⊆ ends n U := subset_union_left.trans_eq he
      have hl := card_le_card (covered hu hh')
      have ho := orbits_le hu hh'
      rw [ends_card (ho.trans hu)] at hl
      exact ⟨by omega,(card_le_card ho).trans_eq hc⟩
    refine mem_biUnion.mpr ⟨n,hn.few hX (by omega),?_⟩
    by_cases hz : (orbits n X).card = 3
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,hn,hz⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,hn,by omega⟩)
  have hc : ((few X).card:ℝ) ≤ 25 := by
    exact_mod_cast card_image_le.trans (show (X ×ˢ X).card ≤ 25 by rw [card_product,hX])
  refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => wt_pos a _)).trans ?_
  refine (family_cost a _ _).trans ((sum_le_card_nsmul _ _ (3*σ)
    fun n _ => part_cost hX ha hu hs n).trans ?_)
  rw [nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hc ((a.pos 0).trans (ha 0))]

def link (a : Coin) (T X Y : V) := if Balanced (X ∪ Y ∪ T)
  then wt a X * wt a Y * wt a T / 2 else 0

lemma link_pos (a : Coin) (T X Y : V) : 0 ≤ link a T X Y := by
  unfold link
  split
  · exact div_nonneg (mul_nonneg (mul_nonneg (wt_pos a X) (wt_pos a Y)) (wt_pos a T))
      (by norm_num)
  · exact le_rfl

lemma link_symm (a : Coin) (T X Y : V) : link a T X Y = link a T Y X := by
  rw [link,link,union_comm X,mul_comm (wt a X)]

lemma parted (a : Coin) (hx : X.card ≤ 3) (hy : Y.card ≤ 3) (ht : T.card = 2) :
    Octa.kernel a (X ∪ Y ∪ T) = wt a (X ∪ Y ∪ T) - link a T X Y := by
  unfold Octa.kernel link
  split
  · next h =>
      have he := h.card
      have hr := card_union_le X Y
      have hq := card_union_le (X ∪ Y) T
      have h1 : Disjoint X Y := by rw [← card_union_eq_card_add_card]; omega
      have h2 : Disjoint (X ∪ Y) T := by rw [← card_union_eq_card_add_card]; omega
      unfold wt
      rw [prod_union h2,prod_union h1]
      ring
  · ring

lemma row (hX : X ∈ three S) (ht : T.card = 2) (ha : ∀ i, a.p i ≤ σ)
    (hu : ∀ n, a.total n ≤ 2) (hs : σ ≤ 1/10) :
    ∑ Y ∈ three S, link a T X Y ≤
      if X.card = 3 then 75 * σ * wt a T * variance a X else 0 := by
  have hc := (in_three.mp hX).2
  have hg := card_union_le X T
  have hp := (a.pos 0).trans (ha 0)
  by_cases hh : (X ∪ T).card = 5
  · have hx : X.card = 3 := by omega
    have hb : (1:ℝ)/2 ≤ blank a X := by
      have hi : (1-σ)^3 ≤ blank a X := by
        rw [← hx,← prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun i _ =>
          sub_le_sub_left (ha i) _)
      exact le_trans (b := (1-1/10:ℝ)^3) (by norm_num)
        ((pow_le_pow_left₀ (by norm_num) (by linarith) _).trans hi)
    have hl := five_cost (S := S) hh ha hu (by linarith)
    rw [ite_eq_left hx,variance]
    calc
      _ = wt a T * wt a X *
          (∑ Y ∈ three S with Balanced (X ∪ T ∪ Y), wt a Y)/2 := by
        rw [sum_filter,Finset.mul_sum,Finset.sum_div]
        refine sum_congr rfl fun Y _ => ?_
        rw [link,union_right_comm]
        split <;> ring
      _ ≤ _ := by
        have h1 := mul_nonneg (wt_pos a T) (wt_pos a X)
        linarith only [mul_le_mul_of_nonneg_left hl h1,
          mul_le_mul_of_nonneg_left hb (mul_nonneg hp h1)]
  refine le_trans (b := 0) (sum_nonpos fun Y hy => ?_) ?_
  · have hn : ¬Balanced (X ∪ Y ∪ T) := by
      rw [union_right_comm]
      exact fun he => hh (five_split he (by omega) (in_three.mp hy).2).1
    rw [link,ite_eq_right hn]
  · split
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) (wt_pos a _))
        (variance_pos _ _)
    · exact le_rfl

end Erdos749.Moment.Localize
