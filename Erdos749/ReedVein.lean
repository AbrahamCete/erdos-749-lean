import Erdos749.ReedOre
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Each long logarithmic band retains its reciprocal mass even after
the previous degree choices have vetoed a sparse list. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

open Real

variable {B : Finset Word} {d r : ℕ}

lemma half_scale (h : 32 ≤ r) : 4096 * (2*r+1) ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ]
    omega

lemma full_scale (h : 64 ≤ d) : 1024 * d * (1 + 2^(d/2+1)) ≤ 2^d := by
  have hh : 4096 * d ≤ 2^(d/2) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (half_scale (by omega))
  have hi : 1 + 2^(d/2+1) ≤ 4 * 2^(d/2) := by
    rw [pow_succ]
    have : 0 < 2^(d/2) := by positivity
    omega
  calc
    _ ≤ 1024 * d * (4 * 2^(d/2)) := Nat.mul_le_mul_left _ hi
    _ = 4096 * d * 2^(d/2) := by ring
    _ ≤ 2^(d/2) * 2^(d/2) := Nat.mul_le_mul_right _ hh
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma ore_rich (hc : Clean B) (hd : 64 ≤ d) :
    1023 * 2^d ≤ 1024 * d * #(ore B d) := by
  have h := supply B hc (by omega : d ≠ 0)
  linarith [full_scale hd]

def credit (p : Word) : ℝ := 1 / 2^p.natDegree

lemma credit_pos (p : Word) : 0 < credit p := by unfold credit; positivity

theorem ore_credit (hc : Clean B) (hd : 64 ≤ d) :
    1023 / 1024 * (1 / (d : ℝ)) ≤ ∑ p ∈ ore B d, credit p := by
  have he : ∑ p ∈ ore B d, credit p = ∑ _ ∈ ore B d, 1 / (2:ℝ)^d :=
    sum_congr rfl fun p hp => by rw [credit,(mem_ore.mp hp).2.1]
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (ore_rich hc hd)
  have hg : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  push_cast at hi
  rw [he,sum_const,nsmul_eq_mul]
  field_simp
  linarith

private lemma log_gap {d : ℕ} (hd : 0 < d) :
    log (↑(d+1 : ℕ) : ℝ) - log d ≤ 1 / d := by
  rw [Nat.cast_add,Nat.cast_one,← log_div (by positivity) (by positivity)]
  exact (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq (by field_simp; ring))

lemma harmonic_mass (hr : 0 < r) :
    693 ≤ ∑ d ∈ Ico r (r*2^1000), 1 / (d : ℝ) := by
  have he : r ≤ r*2^1000 := Nat.le_mul_of_pos_right _ (by positivity)
  have hh : (693:ℝ) ≤ log (↑(r*2^1000 : ℕ) : ℝ) - log r := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),
      log_pow]
    norm_num
    linarith [log_two_gt_d9]
  refine hh.trans ?_
  rw [← sum_Ico_sub (fun n => log (n : ℝ)) he]
  refine sum_le_sum fun d hd => ?_
  exact log_gap (hr.trans_le (mem_Ico.mp hd).1)

def band (r : ℕ) := Ico r (r*2^1000)

lemma veto {T : Finset ℕ} (ht : #T ≤ r) (hr : 0 < r) :
    692 ≤ ∑ d ∈ band r \ T, 1 / (d : ℝ) := by
  let f (n : ℕ) := 1 / (n:ℝ)
  have he : ∑ d ∈ band r ∩ T, f d ≤ 1 := by
    have hh := sum_le_card_nsmul (band r ∩ T) f (1 / r) fun i hi =>
      one_div_le_one_div_of_le (by positivity)
        (Nat.cast_le.mpr (mem_Ico.mp (mem_inter.mp hi).1).1)
    rw [nsmul_eq_mul,← mul_div_assoc,mul_one] at hh
    exact hh.trans ((div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans ht)))
  have ha := sum_sdiff (f:=f) (inter_subset_left (s₁:=band r) (s₂:=T))
  rw [show band r \ (band r ∩ T) = band r \ T by ext; simp] at ha
  change 692 ≤ ∑ d ∈ band r \ T, f d
  have hh : 693 ≤ ∑ d ∈ band r, f d := harmonic_mass hr
  linarith

def vein (B : Finset Word) (r : ℕ) (T : Finset ℕ) :=
  (band r \ T).biUnion (ore B)

lemma mem_vein {p : Word} {T : Finset ℕ} :
    p ∈ vein B r T ↔ p.natDegree ∈ band r ∧ p.natDegree ∉ T ∧ Irreducible p ∧ p ∉ B := by
  simp [vein]
  grind

theorem enough (hc : Clean B) (hr : 64 ≤ r) {T : Finset ℕ} (ht : #T ≤ r) :
    690 ≤ ∑ p ∈ vein B r T, credit p := by
  have hh : (↑(band r \ T) : Set ℕ).PairwiseDisjoint (ore B) := by
    intro x _ y _ hn
    exact disjoint_left.mpr fun _ hp hq =>
      hn ((mem_ore.mp hp).2.1.symm.trans (mem_ore.mp hq).2.1)
  rw [vein,sum_biUnion hh]
  refine le_trans (b:=1023/1024 * ∑ d ∈ band r \ T, 1 / (d:ℝ)) ?_ ?_
  · linarith [veto ht (by omega)]
  rw [mul_sum]
  exact sum_le_sum fun _ hd => ore_credit hc (hr.trans (mem_Ico.mp (mem_sdiff.mp hd).1).1)

end Erdos749.Reed
