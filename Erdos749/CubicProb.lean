import Erdos749.CubicProfile

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

lemma central_min {n : ℕ} (h : 0 < n) : 1/2 ≤ (n:ℝ)*central n := by
  induction n,h using Nat.le_induction with
  | base => norm_num [central]
  | succ n _ ih =>
    push_cast
    linarith only [central_step n,central_pos n,ih]

lemma p_eq (n : ℕ) : p n = 2*central n+d n := rfl

lemma p_early {n : ℕ} (hn : n < 6) : 0 ≤ p n ∧ p n ≤ 1 := by
  interval_cases n <;>
    norm_num [p_eq,d,diff,via_range,G,J,b,central,B,List.getD,sum_range_succ]

lemma p_range (n : ℕ) : 0 ≤ p n ∧ p n ≤ 1 := by
  by_cases hn : n < 6
  · exact p_early hn
  have hh : 6 ≤ n := by omega
  have hr : (6:ℝ) ≤ n := by exact_mod_cast hh
  have ht := d_bounds hh
  have hu : central n ≤ 1/4 :=
    (central_anti hh).trans (by norm_num [central])
  rw [p_eq]
  constructor
  · apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < (n:ℝ))
    linarith only [central_min (show 0 < n by omega),ht.1]
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ))
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n),ht.2,hr]

def coin : Coin := ⟨p,fun n => (p_range n).1,fun n => (p_range n).2⟩

lemma d_size (n : ℕ) : ((n:ℝ)+1)*|d n| ≤ 12 := by
  have he : |d n| ≤ 2 := by
    have := p_range n
    rw [p_eq] at this
    exact abs_le.mpr ⟨by linarith [central_le n],by linarith [central_pos n]⟩
  rcases lt_or_ge n 6 with hn|hn
  · have hh : (n:ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
    nlinarith
  · have hh : (n:ℝ)*|d n| ≤ 5/2 := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← abs_mul]
      exact abs_le.mpr ⟨by linarith [(d_bounds hn).1],(d_bounds hn).2⟩
    linarith

lemma d_le (n : ℕ) : |d n| ≤ 48*central n^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  have := b_lower n
  unfold b at this
  linarith only [this,d_size n]

lemma p_le (n : ℕ) : p n ≤ 50*central n := by
  rw [p_eq]
  nlinarith only [d_le n,le_abs_self (d n),
    mul_le_of_le_one_left (central_pos n).le (central_le n)]

lemma G_size (i : ℕ) : |G i| ≤ 4*central i ∧ |step G i| ≤ 4*central i := by
  by_cases hi : i < 4
  · interval_cases i <;>
      norm_num [G,J,b,central,B,List.getD,sum_range_succ,via_range,step]
  have hh : step G i = 3/2*step J i := by
    rw [step,G_late (by omega : 4 ≤ i+1),G_late (by omega : 4 ≤ i),step]
    ring
  rw [hh,G_late (by omega : 4 ≤ i)]
  have he := J_step i
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [J_nonneg i,J_le i,central_pos i]

lemma G_diff (i : ℕ) : ((i:ℝ)+1) * |diff (G ⋆₀ G) (i+1)| ≤ 48 := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1),← abs_mul,diff_step]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he : (∑ p ∈ antidiagonal i, 48*(central p.1*central p.2)) = (48:ℝ) := by
    rw [← Finset.mul_sum]
    change 48*(central ⋆₀ central) i = 48
    rw [cc,mul_one]
  rw [← he]
  refine sum_le_sum fun p _ => ?_
  change |step G p.1*G p.2 + G p.1*step G p.2 - G p.1*G p.2| ≤ _
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,abs_mul]
  have H (a b : ℝ) (ha : |a| ≤ 4*central p.1) (hb : |b| ≤ 4*central p.2) :
      |a| * |b| ≤ 16*(central p.1*central p.2) := by
    apply (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans
    exact le_of_eq (by ring)
  linarith only [H _ _ (G_size p.1).2 (G_size p.2).1,
    H _ _ (G_size p.1).1 (G_size p.2).2,H _ _ (G_size p.1).1 (G_size p.2).1]

end Erdos749.Moment.Cubic
