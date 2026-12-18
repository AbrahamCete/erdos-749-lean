import Erdos749.Truncation

open Finset Real Filter
open scoped Pointwise Classical
noncomputable section
namespace Erdos749.Width

/-!
A finite almost-orthogonality estimate. No relation between the tested
sets at different scales is required, not even nesting.
-/

def decay (i j : ℕ) : ℝ := (1/2:ℝ)^((i-j)+(j-i))

lemma decay_symm (i j : ℕ) : decay i j = decay j i := by
  unfold decay
  rw [add_comm]

lemma decay_nn (i j : ℕ) : 0 ≤ decay i j := by unfold decay; positivity

lemma geo_le (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    linarith

lemma decay_row {m i : ℕ} (hi : i ∈ range m) : ∑ j ∈ range m, decay i j ≤ 3 := by
  let k := m-(i+1)
  have he : m = i+1+k := by
    have := mem_range.mp hi
    omega
  rw [he, sum_range_add]
  have hl : ∑ j ∈ range (i+1), decay i j ≤ 2 := by
    rw [← sum_range_reflect]
    apply le_trans _ (geo_le (i+1))
    refine sum_le_sum fun j hj => ?_
    have := mem_range.mp hj
    unfold decay
    rw [show i - (i+1-1-j) + (i+1-1-j-i) = j by omega]
  have hr : ∑ j ∈ range k, decay i (i+1+j) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (geo_le k) (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [Finset.mul_sum, show (1/2:ℝ)*2 = 1 by norm_num] at hh
    apply le_trans _ hh
    refine sum_le_sum fun j _ => ?_
    unfold decay
    rw [show i - (i+1+j) + (i+1+j-i) = j+1 by omega, pow_succ']
  linarith

variable {α : Type*}

def window (B : ℕ → Finset α) (j : ℕ) (d : α) : ℝ :=
  if d ∈ B j then 1 / 2^j else 0

def test (T : Finset α) (B : ℕ → Finset α) (D : α → ℝ) (i : ℕ) :=
  ∑ d ∈ T, D d * window B i d

def recon (m : ℕ) (B : ℕ → Finset α) (a : ℕ → ℝ) (d : α) :=
  ∑ i ∈ range m, a i * window B i d

lemma window_bound (B : ℕ → Finset α) (i : ℕ) (d : α) :
    0 ≤ window B i d ∧ window B i d ≤ 1 / (2:ℝ)^i := by
  unfold window
  split <;> constructor <;> norm_num

lemma window_pair_le (T : Finset α) {B : ℕ → Finset α} {i j : ℕ}
    (hi : (B i).card ≤ 2*4^i) (hij : i ≤ j) :
    ∑ d ∈ T, window B i d * window B j d ≤ 2 * decay i j := by
  have hh : ∑ d ∈ T, window B i d ≤ 2*(2:ℝ)^i := by
    unfold window
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (((T.filter (· ∈ B i)).card:ℕ):ℝ) ≤ 2*(4:ℝ)^i := by
      exact_mod_cast (card_le_card (show T.filter (· ∈ B i) ⊆ B i from
        fun _ h => (mem_filter.mp h).2)).trans hi
    apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1:ℝ)/2^i)).trans
    rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
    field_simp
    exact le_rfl
  calc
    _ ≤ ∑ d ∈ T, window B i d * (1/(2:ℝ)^j) := by
      exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (window_bound B j d).2
        (window_bound B i d).1
    _ ≤ 2 * (2:ℝ)^i * (1 / (2:ℝ)^j) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
      unfold decay
      rw [show i-(i+k)+(i+k-i) = k by omega, pow_add, div_pow]
      field_simp
      simp

lemma window_pair (T : Finset α) {B : ℕ → Finset α} {i j : ℕ}
    (hi : (B i).card ≤ 2*4^i) (hj : (B j).card ≤ 2*4^j) :
    ∑ d ∈ T, window B i d * window B j d ≤ 2 * decay i j := by
  rcases le_total i j with he | he
  · exact window_pair_le T hi he
  · rw [decay_symm]
    simpa only [mul_comm (window B i _) (window B j _)] using window_pair_le T hj he

lemma recon_sq (T : Finset α) (m : ℕ) (B : ℕ → Finset α) (a : ℕ → ℝ) :
    ∑ d ∈ T, recon m B a d ^ 2 =
    ∑ i ∈ range m, ∑ j ∈ range m, a i * a j * ∑ d ∈ T, window B i d * window B j d := by
  simp only [recon, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun d _ => by ring

lemma recon_bound (T : Finset α) {m : ℕ} {B : ℕ → Finset α} (a : ℕ → ℝ)
    (hB : ∀ i ∈ range m, (B i).card ≤ 2*4^i) (ha : ∀ i, 0 ≤ a i) :
    ∑ d ∈ T, recon m B a d ^ 2 ≤ 6 * ∑ i ∈ range m, a i ^ 2 := by
  have hh : ∑ i ∈ range m, ∑ j ∈ range m, a i^2 * decay i j ≤
      3 * ∑ i ∈ range m, a i^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (decay_row hi) (sq_nonneg _)
  rw [recon_sq]
  calc
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m,
        (a i ^ 2 * decay i j + a j ^ 2 * decay j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      apply (mul_le_mul_of_nonneg_left (window_pair T (hB i hi) (hB j hj))
        (mul_nonneg (ha i) (ha j))).trans
      rw [decay_symm j]
      linarith only [mul_nonneg (sq_nonneg (a i - a j)) (decay_nn i j)]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => a j ^ 2 * decay j i)]
      linarith only [hh]

theorem frame (T : Finset α) {m : ℕ} {B : ℕ → Finset α} {D : α → ℝ}
    (hB : ∀ i ∈ range m, (B i).card ≤ 2*4^i) (hD : ∀ d ∈ T, 0 ≤ D d) :
    ∑ i ∈ range m, test T B D i ^ 2 ≤ 6 * ∑ d ∈ T, D d ^ 2 := by
  let a := test T B D
  have ha : ∀ i, 0 ≤ a i := fun i => sum_nonneg fun d hd =>
    mul_nonneg (hD _ hd) (window_bound B i d).1
  have hi : ∑ d ∈ T, D d * recon m B a d = ∑ i ∈ range m, a i^2 := by
    simp only [recon, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sq]; rhs; unfold a test
    rw [Finset.mul_sum]
    exact sum_congr rfl fun d _ => by ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq T D (recon m B a)
  rw [hi] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (recon_bound T a hB ha)
    (sum_nonneg fun _ _ => sq_nonneg _))
  change (∑ i ∈ range m, a i^2) ≤ _
  by_contra! h'
  have hn : 0 < ∑ i ∈ range m, a i^2 := lt_of_le_of_lt (by positivity) h'
  linarith only [hh, mul_lt_mul_of_pos_left h' hn]

end Erdos749.Width
