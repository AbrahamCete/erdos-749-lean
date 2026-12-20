import Erdos749.MosaicPair

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
Measure the influence of a proposed pair on every *other* centre.
This lets the reference intensity adapt to dense or even saturated
prescribed patterns, instead of treating every old sum as forbidden.
-/

variable {X Y S T : V} {n i j m R L : ℕ} {a : Coin} {δ σ : ℝ}

lemma shade_mono (h : i ≤ j) : shade j ≤ shade i := by
  unfold shade; split_ifs <;> norm_num <;> omega

lemma values_mono (h : X ⊆ Y) : values X ⊆ values Y := by
  intro t ht
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_image₂.mp ht
  exact mem_image₂.mpr ⟨_,h hi,_,h hj,rfl⟩

lemma mass_mono (h : X ⊆ Y) : mass Y ≤ mass X := by
  rw [mass_prod X (values_mono h)]
  exact prod_le_prod₀ (fun _ _ => (shade_le _).1) fun _ _ => shade_mono (rmono h _)

def price (c d : ℕ) := if shade c = shade d then (1:ℝ) else shade d / shade c

lemma price_bounds (h : i ≤ j) : 0 ≤ price i j ∧ price i j ≤ 1 := by
  unfold price
  split
  · norm_num
  next hn =>
    have he := shade_mono h
    have hh := lt_of_le_of_lt (shade_le _).1 (lt_of_le_of_ne he (Ne.symm hn))
    exact ⟨div_nonneg (shade_le _).1 hh.le,(div_le_one hh).mpr he⟩

lemma price_mul (h : i ≤ j) : shade i * price i j = shade j := by
  unfold price
  split
  next he => rwa [mul_one]
  next hn =>
    have hh := lt_of_le_of_lt (shade_le _).1 (lt_of_le_of_ne (shade_mono h) (Ne.symm hn))
    exact mul_div_cancel₀ _ hh.ne'

def impact (X Y : V) (n : ℕ) :=
  ∏ m ∈ (values Y).erase n, price (r X m) (r Y m)

lemma impact_bounds (h : X ⊆ Y) (n) : 0 ≤ impact X Y n ∧ impact X Y n ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (price_bounds (rmono h _)).1,
    prod_le_one₀ (fun _ _ => (price_bounds (rmono h _)).1) fun _ _ =>
      (price_bounds (rmono h _)).2⟩

lemma impact_prod (hx : X ⊆ Y) (hy : values Y ⊆ S) (n) :
    impact X Y n = ∏ m ∈ S.erase n, price (r X m) (r Y m) := by
  refine prod_subset (erase_subset_erase n hy) fun i hi hg => ?_
  have he : r Y i = 0 := Nat.eq_zero_of_not_pos fun g =>
    hg (mem_erase.mpr ⟨(mem_erase.mp hi).1,rpos g⟩)
  have hh : r X i = 0 := Nat.eq_zero_of_le_zero ((rmono hx _).trans he.le)
  rw [he,hh,price,ite_eq_left rfl]

lemma bump_change (hx : X ⊆ Y) (hn : r Y n = r X n + 2) (j) :
    bumped Y n j = bumped X n (j+1) * impact X Y n := by
  have he := values_mono hx
  have hg : n ∈ values Y := rpos (by omega : 0 < r Y n)
  rw [bumped_prod (subset_refl _) hg,bumped_prod he hg,hn,
    show r X n + 2 + 2*j = r X n + 2*(j+1) by omega,mul_right_comm _ _ (impact X Y n),
    impact,← prod_mul_distrib]
  exact congrArg (· * _) (prod_congr rfl fun _ _ => (price_mul (rmono hx _)).symm)

def load (a : Coin) (X : V) (n : ℕ) :=
  ∑ i ∈ slots n, a.prob n i * impact X (extend n i X) n

lemma load_bounds (a : Coin) (X n) : 0 ≤ load a X n ∧ load a X n ≤ a.total n :=
  ⟨sum_nonneg (fun _ _ => mul_nonneg (a.prob_pos _ _) (impact_bounds (grow _ _ _) _).1),
    sum_le_sum (fun _ _ => mul_le_of_le_one_right (a.prob_pos _ _)
      (impact_bounds (grow _ _ _) _).2)⟩

end Erdos749.Moment.Mosaic
