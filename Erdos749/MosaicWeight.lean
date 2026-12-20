import Erdos749.QuintCone

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
A projective kernel for cap eight. Each eight-fold sum contributes
its own factor one half, even when several such sums use the same
vertices. We will test the entire representation patterns of a bounded
number of sums at once, not just individual moments.
-/

variable {X Y S T : V} {n i j R : ℕ}

abbrev r (X : V) (n : ℕ) := sumRep (↑X : Set ℕ) n
def values (X : V) := image₂ (· + ·) X X
def Safe (X : V) := ∀ n, r X n ≤ 8

lemma rmono (hx : X ⊆ Y) (n) : r X n ≤ r Y n := by
  rw [r,r,← Quint.reps_card,← Quint.reps_card]
  apply card_le_card
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h₁,hx h₂,hx h₃⟩

lemma rpos (h : 0 < r X n) : n ∈ values X := by
  rw [r,← Quint.reps_card] at h
  obtain ⟨a,hp⟩ := card_pos.mp h
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hp
  exact mem_image₂.mpr ⟨a,h₂,n-a,h₃,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp h₁))⟩

def shade (c : ℕ) : ℝ := if c < 8 then 1 else if c = 8 then 1/2 else 0
def rate (c j : ℕ) := shade (c+2*j) / shade c

lemma shade_le (c) : 0 ≤ shade c ∧ shade c ≤ 1 := by
  unfold shade;split_ifs <;> norm_num

lemma shade_pos (h : i ≤ 8) : 1/2 ≤ shade i := by
  unfold shade;split_ifs <;> norm_num
  omega

lemma shade_zero (h : 8 < i) : shade i = 0 := by simp [shade,h.not_gt,h.ne']

lemma rate_le (c j) : 0 ≤ rate c j ∧ rate c j ≤ 1 := by
  refine ⟨div_nonneg (shade_le _).1 (shade_le _).1,?_⟩
  rcases le_or_gt c 8 with hc|hc
  · rw [rate,div_le_iff₀ (lt_of_lt_of_le (by norm_num) (shade_pos hc)),one_mul]
    unfold shade
    split_ifs <;> norm_num <;> omega
  · simp [rate,shade_zero hc]

lemma shift (c j) : shade c * rate c j = shade (c+2*j) := by
  rcases le_or_gt c 8 with hc|hc
  · exact mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) (shade_pos hc)))
  · rw [shade_zero hc,zero_mul,shade_zero (by omega : 8 < c+2*j)]

def mass (X : V) := ∏ m ∈ values X, shade (r X m)
def bumped (X : V) (n j : ℕ) := mass X * rate (r X n) j

lemma mass_bounds (X) : 0 ≤ mass X ∧ mass X ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (shade_le _).1,prod_le_one₀ (fun _ _ => (shade_le _).1)
    fun _ _ => (shade_le _).2⟩

lemma bumped_bounds (X n j) : 0 ≤ bumped X n j ∧ bumped X n j ≤ 1 :=
  ⟨mul_nonneg (mass_bounds X).1 (rate_le _ _).1,
    (mul_le_of_le_one_left (rate_le _ _).1 (mass_bounds X).2).trans (rate_le _ _).2⟩



lemma mass_zero (h : ¬ Safe X) : mass X = 0 := by
  unfold Safe at h;push Not at h
  obtain ⟨n,hn⟩ := h
  exact prod_eq_zero (rpos (by omega : 0 < r X n)) (shade_zero hn)

lemma mass_prod (X : V) (h : values X ⊆ S) :
    mass X = ∏ m ∈ S, shade (r X m) := by
  refine prod_subset h fun i _ hi => ?_
  have he : r X i = 0 := Nat.eq_zero_of_not_pos fun g => hi (rpos g)
  rw [he]; norm_num [shade]

lemma bumped_prod (h : values X ⊆ S) (hn : n ∈ S) (j) :
    bumped X n j = (∏ m ∈ S.erase n, shade (r X m)) * shade (r X n+2*j) := by
  rw [bumped,mass_prod X h,← prod_erase_mul _ _ hn,mul_assoc,shift]

lemma bumped_zero (X n) : bumped X n 0 = mass X := by
  let S := insert n (values X)
  have he : values X ⊆ S := subset_insert _ _
  have hn : n ∈ S := mem_insert_self _ _
  rw [bumped_prod he hn,mass_prod X he,← prod_erase_mul _ _ hn]
  simp

/-- The diagonal reserve is fixed once δ is chosen. Only the
pointwise bound σ needs to vary with the patch size. -/
structure Sparse (a : Coin) (δ σ : ℝ) : Prop
    extends Quint.Control a δ (δ^2/10000000000000000) where
  size_pos : 0 < σ
  pointwise : ∀ i, a.p i ≤ σ

end Erdos749.Moment.Mosaic
