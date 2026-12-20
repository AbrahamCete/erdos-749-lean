import Erdos749.ShardRound

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

/-! A two-lane schedule with continuous physical clocks but jumping prime widths.
Lengths and widths are measured in units of raw digit entropy. -/

def c : ℝ := 46028937 / 100000000
def r : ℝ := 9824488 / 100000000
def j : ℝ := 3839888 / 100000000
def w : ℝ := c - r
def T : ℝ := w / r

def X (u t : ℝ) : ℝ := max (j*t+r*u) (c*t-w*u)
def Y (u t : ℝ) : ℝ := c*t-X u t
def P (u t : ℝ) : ℝ := min (t-2*w*u) (c*t+(T-1)*w*u)
def Q (u t : ℝ) : ℝ := t-P u t

lemma c_pos : 0 < c := by norm_num [c]
lemma c_small : c < 1 / 2 := by norm_num [c]
lemma T_big : 2 < T := by norm_num [T, w, c, r]

lemma p_end (u : ℝ) (hu : 0 ≤ u) : P u (T*u) = Q (T*u) (T*u) := by
  unfold Q P
  rw [min_eq_right, min_eq_left] <;> unfold T w c r <;> linarith

lemma q_end (u : ℝ) (hu : 0 ≤ u) : Q u (T*u) = P (T*u) (T*u) := by
  unfold Q at *
  linarith [show P u (T*u) = T*u - P (T*u) (T*u) from p_end u hu]

lemma p_mono (u : ℝ) {l k : ℝ} (hlk : l ≤ k) : P u l ≤ P u k :=
  min_le_min (by linarith) (by linarith [mul_le_mul_of_nonneg_left hlk c_pos.le])

lemma q_mono (u : ℝ) {l k : ℝ} (hlk : l ≤ k) : Q u l ≤ Q u k := by
  unfold Q P
  rcases le_total (l-2*w*u) (c*l+(T-1)*w*u) with a|a
  · rw [min_eq_left a]
    linarith [min_le_left (k-2*w*u) (c*k+(T-1)*w*u)]
  · rw [min_eq_right a]
    linarith [min_le_right (k-2*w*u) (c*k+(T-1)*w*u),
      mul_nonneg (show 0 ≤ 1 - c by linarith [c_small]) (sub_nonneg.mpr hlk)]

lemma x_lower {u l : ℝ} (hu : 0 ≤ u) (hl : u ≤ l) : l / 16 ≤ X u l := by
  unfold X
  apply le_sup_of_le_right
  unfold w c r
  linarith

lemma y_lower {u l : ℝ} (hu : 0 ≤ u) (hl : u ≤ l) (ht : l ≤ T*u) :
    l / 16 ≤ Y u l := by
  unfold Y X
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, max_le_iff]
  unfold T w c r at ht
  unfold w c r j
  constructor <;> linarith

lemma x_room {u l : ℝ} (hu : 0 ≤ u) (hl : u ≤ l) (ht : l ≤ T*u) :
    2 * X u l ≤ P u l := by
  unfold X P
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), max_le_iff, le_min_iff, le_min_iff]
  unfold T w c r at ht
  unfold T w c r j
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma y_bound (u l : ℝ) : Y u l ≤ w*u ∧ Y u l ≤ (c-j)*l-r*u := by
  unfold Y X
  constructor <;> linarith [le_max_left (j*l+r*u) (c*l-w*u), le_max_right (j*l+r*u) (c*l-w*u)]

lemma q_lower (u l : ℝ) : 2*w*u ≤ Q u l ∧ (1-c)*l-(T-1)*w*u ≤ Q u l := by
  unfold Q P
  constructor <;> linarith [min_le_left (l-2*w*u) (c*l+(T-1)*w*u),
    min_le_right (l-2*w*u) (c*l+(T-1)*w*u)]

lemma y_calm (u l k : ℝ) : Y u l + Y u k ≤ Q u l := by
  linarith [(y_bound u k).1, (y_bound u l).1, (q_lower u l).1]

end Erdos749.Glide
