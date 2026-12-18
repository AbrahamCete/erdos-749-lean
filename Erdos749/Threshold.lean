import Erdos749.Obstruction

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
The positive-density subproblem is *equivalent* to positive lower
square-root growth for a set with bounded ordered representations.
The two estimates are finite; neither implication loses a subsequence.
-/

def growth (A : Set ℕ) :=
  atTop.liminf (fun n : ℕ => preCount A n / √(n:ℝ))

lemma image_subset (A : Set ℕ) (n : ℕ) :
    box (A+A) n ⊆ (pairs (box A n)).image total := by
  intro s hs
  obtain ⟨hl, hm⟩ := mem_box.mp hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hm
  exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨mem_box.mpr ⟨by omega,ha⟩,
    mem_box.mpr ⟨by omega,hb⟩⟩, rfl⟩

lemma sumset_upper (A : Set ℕ) (n : ℕ) :
    preCount (A+A) n ≤ preCount A n ^ 2 := by
  have h := (card_le_card (image_subset A n)).trans card_image_le
  rw [pairs, card_product] at h
  unfold preCount
  rw [sq]
  exact_mod_cast h

lemma sumset_lower {A : Set ℕ} {C : ℝ} (hc : GlobalCap A C) (n : ℕ) :
    preCount A ((n+1)/2) ^ 2 ≤ C * preCount (A+A) n := by
  let m := (n+1)/2
  have hh : ∀ p ∈ pairs (box A m), total p ∈ box (A+A) n := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨ha, ha'⟩ := mem_box.mp hx
    obtain ⟨hb, hb'⟩ := mem_box.mp hy
    refine mem_box.mpr ⟨?_, Set.mem_add.mpr ⟨p.1,ha',p.2,hb',rfl⟩⟩
    unfold total
    omega
  have h := group_count hh (fun _ => 1)
  simp only [pairs, sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, mul_one] at h
  rw [preCount, sq, h]
  apply (sum_le_sum (s := box (A+A) n) fun i _ => hc.box m i).trans
  simp [preCount, mul_comm]

lemma partial_le_one (S : Set ℕ) (n : ℕ) : S.partialDensity Set.univ n ≤ 1 := by
  rw [partial_eq]
  by_cases hn : n = 0
  · simp [hn]
  · rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)), one_mul]
    exact preCount_le _ _

lemma lower_from_partial {S : Set ℕ} {d : ℝ}
    (hd : ∀ᶠ n in atTop, d ≤ S.partialDensity Set.univ n) : d ≤ S.lowerDensity :=
  le_liminf_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall (partial_le_one S))).isCoboundedUnder_ge hd

lemma lower_nn (S : Set ℕ) : 0 ≤ S.lowerDensity := lower_from_partial
  (Eventually.of_forall fun n => by
    rw [partial_eq]; exact div_nonneg (preCount_nn _ _) (Nat.cast_nonneg _))

lemma growth_eventual {A : Set ℕ} {c : ℝ} (hc : c < growth A) :
    ∀ᶠ n : ℕ in atTop, c * √(n:ℝ) ≤ preCount A n := by
  have hn : ∀ᶠ n in atTop, 0 ≤ preCount A n / √(n:ℝ) :=
    Eventually.of_forall fun n => div_nonneg (preCount_nn _ n) (sqrt_nonneg _)
  filter_upwards [eventually_lt_of_lt_liminf hc (isBoundedUnder_of_eventually_ge hn),
    eventually_gt_atTop 0] with n hh hp
  exact ((lt_div_iff₀ (by positivity : 0 < √(n:ℝ))).mp hh).le

lemma growth_from_eventual {A : Set ℕ} {C c : ℝ} (hc : GlobalCap A C)
    (h : ∀ᶠ n : ℕ in atTop, c * √(n:ℝ) ≤ preCount A n) : c ≤ growth A := by
  have hC := hc.nn
  have hh : ∀ᶠ n in atTop, preCount A n / √(n:ℝ) ≤ √(2*C) := by
    filter_upwards [eventually_gt_atTop 0] with n hp
    rw [div_le_iff₀ (by positivity : 0 < √(n:ℝ))]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    exact preCount_sq hc n
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le hh).isCoboundedUnder_ge
  filter_upwards [h, eventually_gt_atTop 0] with n hn hp
  exact (le_div_iff₀ (by positivity : 0 < √(n:ℝ))).mpr hn

theorem lower_density_of_growth {A : Set ℕ} {C c : ℝ} (hc : GlobalCap A C) (hp : 0 < C)
    (hc' : 0 ≤ c) (h : ∀ᶠ n : ℕ in atTop, c * √(n:ℝ) ≤ preCount A n) :
    c^2/(2*C) ≤ (A+A).lowerDensity := by
  obtain ⟨T,ht⟩ := eventually_atTop.1 h
  apply lower_from_partial
  filter_upwards [eventually_ge_atTop (2*T), eventually_gt_atTop 0] with n hn hn'
  let m := (n+1)/2
  have hh := (pow_le_pow_left₀ (by positivity) (ht m (by omega)) 2).trans (sumset_lower hc n)
  rw [mul_pow, sq_sqrt (by positivity)] at hh
  have he : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show n ≤ 2*m by omega)
  rw [partial_eq]
  field_simp
  linarith only [hh, mul_le_mul_of_nonneg_left he (sq_nonneg c)]

theorem growth_of_lower_density {A : Set ℕ} {C d : ℝ} (hc : GlobalCap A C)
    (h : d < (A+A).lowerDensity) (hd : 0 ≤ d) : √d ≤ growth A := by
  apply growth_from_eventual hc
  filter_upwards [density_margin h] with n hn
  apply le_of_sq_le_sq _ (preCount_nn _ _)
  rw [mul_pow, sq_sqrt hd, sq_sqrt (by positivity)]
  exact hn.trans (sumset_upper A n)

theorem positive_iff_growth {A : Set ℕ}
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))) :
    0 < (A+A).lowerDensity ↔ 0 < growth A := by
  obtain ⟨C,hC⟩ := cap_of_bigO h
  constructor
  · intro hd
    exact (sqrt_pos.mpr (half_pos hd)).trans_le
      (growth_of_lower_density hC (half_lt_self hd) (half_pos hd).le)
  · intro hg
    have hc : GlobalCap A (C+1) := fun s => (hC s).trans (by linarith)
    have hp : 0 < C+1 := by linarith [hC.nn]
    exact lt_of_lt_of_le (by have := half_pos hg; positivity)
      (lower_density_of_growth hc hp (half_pos hg).le (growth_eventual (half_lt_self hg)))

theorem cofinite_eight {A : Set ℕ} (h : ∀ᶠ n in atTop, n ∈ A + A) :
    ∃ᶠ n in atTop, 8 ≤ sumRep A n := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  apply frequently_eight
  apply lt_of_lt_of_le (by norm_num : (75881521:ℝ)/76204800 < 999/1000)
  apply lower_from_partial
  filter_upwards [eventually_gt_atTop (1000*T)] with n hn
  have hu : range n ⊆ range T ∪ box (A+A) n := by
    intro i hi
    by_cases h : i < T
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_box.mpr ⟨mem_range.mp hi, hT i (le_of_not_gt h)⟩)
  have he := (card_le_card hu).trans (card_union_le _ _)
  rw [card_range, card_range] at he
  have hf : (n:ℝ) ≤ T + preCount (A+A) n := by unfold preCount; exact_mod_cast he
  have hk : (1000:ℝ)*T < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hk
  rw [partial_eq, le_div_iff₀ hp]
  linarith

end Erdos749
