import Erdos749.LabelCover

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
From sparse square-root peaks to logarithmic density uniformly over
windows. A cold level costs the square of its relative counting rate.
-/

open Real

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

variable {S : Set ℕ} {a : ℕ}

def wall (i : ℕ) := 16^i - 1
def run (S : Set ℕ) (i : ℕ) := harmonic (S+S) (wall i)

lemma wall_mono {i j : ℕ} (h : i ≤ j) : wall i ≤ wall j :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _

lemma harmonic_mono {i j : ℕ} (S : Set ℕ) (h : i ≤ j) :
    harmonic S i ≤ harmonic S j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ =>
    div_nonneg (hit_nn _ _) (den_pos _).le

lemma run_charge (S : Set ℕ) (i : ℕ) :
    (run S (i+1)-run S i)*16^i ≤ preCount (S+S) (16^(i+1)) := by
  have hh : Ico (wall i) (wall (i+1)) ⊆ range (16^(i+1)) := by
    intro x hx
    exact mem_range.mpr ((mem_Ico.mp hx).2.trans_le (Nat.sub_le _ _))
  unfold run harmonic
  rw [← sum_Ico_eq_sub (f := fun s => hit (S+S) s / den s) (wall_mono (Nat.le_succ i)),sum_mul,← sum_hit]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hh
    (fun _ _ _ => hit_nn _ _))
  intro n hn
  have hx : (16:ℝ)^i ≤ den n := by
    have := (mem_Ico.mp hn).1
    unfold wall at this
    unfold den
    exact_mod_cast (by omega : 16^i ≤ n+2)
  exact (mul_le_mul_of_nonneg_left hx (div_nonneg (hit_nn _ _) (den_pos _).le)).trans_eq
    (div_mul_cancel₀ _ (den_pos _).ne')

lemma run_le (S : Set ℕ) (i : ℕ) : run S (i+1)-run S i ≤ 16 := by
  have hh := (run_charge S i).trans (preCount_le _ _)
  push_cast at hh
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 16^i)
  rw [pow_succ,mul_comm _ (16:ℝ)] at hh
  exact hh

lemma run_cold (h : ¬ 4^(i+1) ≤ 4^s*(box S (16^(i+1))).card) :
    (16:ℝ)^s*(run S (i+1)-run S i) ≤ 16 := by
  have hs : (16:ℝ)^s * preCount S (16^(i+1)) ^ 2 ≤ 16^(i+1) := by
    have hh := Nat.pow_le_pow_left (le_of_not_ge h) 2
    rw [mul_pow,square_base,square_base] at hh
    unfold preCount
    exact_mod_cast hh
  have hh := (run_charge S i).trans (sumset_upper S _)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 16^i)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (hs.trans_eq (by rw [pow_succ,mul_comm]))

def mark (S : Set ℕ) (s i : ℕ) : ℝ :=
  if 4^i ≤ 4^s*(box S (16^i)).card then 1 else 0

lemma run_mark (S : Set ℕ) (b i : ℕ) :
    (2*(b:ℝ))*(run S (i+1)-run S i) ≤ 1 + 32*b*mark S (32*b) (i+1) := by
  unfold mark
  split
  next =>
    have := mul_le_mul_of_nonneg_left (run_le S i) (Nat.cast_nonneg (α := ℝ) b)
    linarith
  next h =>
    have hh := run_cold h
    have hx : 32*(b:ℝ) ≤ (16:ℝ)^(32*b) := by
      exact_mod_cast (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 16) (32*b)))
    have hn : 0 ≤ run S (i+1)-run S i :=
      sub_nonneg.mpr (harmonic_mono _ (wall_mono (Nat.le_succ _)))
    linarith only [hh,mul_le_mul_of_nonneg_right hx hn]

lemma sum_marks (S : Set ℕ) (s a N : ℕ) :
    ∑ i ∈ Ico a (a+N), mark S s (i+1) = ((peaks S s (a+1) N).card : ℝ) := by
  have he : ∑ i ∈ Ico a (a+N), mark S s (i+1) =
      ∑ i ∈ Ico (a+1) (a+1+N), mark S s i := by
    refine sum_bij' (fun i _ => i+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals simp only [mem_Ico] at *; intros; omega
  rw [he]
  simp only [mark,← sum_filter,sum_const,nsmul_eq_mul,mul_one,peaks]

theorem uniform_run (h : localCodes S g r d) (b a N : ℕ) :
    (b:ℝ)*(run S (a+N)-run S a) ≤ N+
      (error g r (32*b+d) (32*b*(d+1)) : ℝ) := by
  have hh := sum_le_sum (s := Ico a (a+N)) (fun i _ => run_mark S b i)
  rw [← Finset.mul_sum,sum_Ico_sub (run S) (Nat.le_add_right _ _),
    sum_add_distrib,← Finset.mul_sum,sum_marks,sum_const,Nat.card_Ico] at hh
  simp only [Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one] at hh
  have hc : 32*(b:ℝ)*(peaks S (32*b) (a+1) N).card ≤
      N+(error g r (32*b+d) (32*b*(d+1)) : ℝ) := by
    exact_mod_cast sparse_peaks h (32*b) (32*b) (a+1) N
  linarith only [hh,hc,Nat.cast_nonneg (α := ℝ) (error g r (32*b+d) (32*b*(d+1)))]

end Erdos749.Label
