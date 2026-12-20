import Erdos749.HarborRange

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}
variable {F : State} {η : ℝ}

def miss (A : Set ℕ) (n : ℕ) := #{x ∈ range n | x ∉ A}

lemma miss_add (A : Set ℕ) (n : ℕ) : preCount A n + miss A n = n := by
  rw [preCount, ← Nat.cast_add, box, miss, card_filter_add_card_filter_not, card_range]

lemma scale_miss (F : State) (x n : ℕ) (hx : x ≤ 3*4^n) :
    miss (pile F + pile F) x ≤ 3 + ∑ i ∈ range n, lost (F i)*12 := by
  apply le_trans _ (cover_prefix F n)
  exact card_le_card (filter_subset_filter _ (range_mono hx))

lemma miss_bound (hη : 0 < η) (h : ∀ᶠ i in atTop, (lost (F i) : ℝ) ≤ η * 4^i) :
    ∃ B : ℝ, ∀ᶠ x in atTop, (miss (pile F + pile F) x : ℝ) ≤ B + 16*η*x := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp h
  let B : ℝ := ↑(3 + ∑ j ∈ range i, lost (F j)*12 : ℕ)
  have hc : ∀ n ≥ i, ((3 + ∑ j ∈ range n, lost (F j)*12 : ℕ) : ℝ) ≤
      B + 4*η*4^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      rw [sum_range_succ, ← add_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      linarith [hi n hn]
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop (4^i)] with x hx
  have hp := lt_of_lt_of_le (by positivity : 0 < 4^i) hx
  let n := Nat.log 4 x
  have hn : i ≤ n := Nat.le_log_of_pow_le (by decide) hx
  have ht : x < 4^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hb : (4 : ℝ)^n ≤ x := by exact_mod_cast Nat.pow_log_le_self 4 hp.ne'
  refine (Nat.cast_le.mpr (scale_miss F x (n+1) (by omega))).trans ?_
  refine (hc (n+1) (by omega)).trans ?_
  rw [pow_succ]
  nlinarith

theorem density (hη : 0 < η) (h : ∀ᶠ i in atTop, (lost (F i) : ℝ) ≤ η * 4^i) :
    1-17*η ≤ (pile F + pile F).lowerDensity := by
  obtain ⟨B,hB⟩ := miss_bound hη h
  obtain ⟨M,hM⟩ := exists_nat_gt (B/η)
  apply lower_from_partial
  filter_upwards [hB, eventually_ge_atTop M, eventually_gt_atTop 0] with x hx hm hp
  have he : B < (x : ℝ)*η := (div_lt_iff₀ hη).mp (hM.trans_le (Nat.cast_le.mpr hm))
  rw [partial_eq, le_div_iff₀ (by positivity : 0 < (x : ℝ))]
  linarith [miss_add (pile F + pile F) x]

theorem full_density (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (lost (F i) : ℝ) ≤ ε * 4^i) :
    1 ≤ (pile F + pile F).lowerDensity := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  linarith [density (by positivity) (h (ε/18) (by positivity))]

end Erdos749.Harbor
