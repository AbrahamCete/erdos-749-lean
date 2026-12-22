import Erdos749.NarrowsLedger

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (desk n).width)}

set_option exponentiation.threshold 2048

lemma far_price (h : Ready n K L B) (hh : Result A F C L b₀ (F n))
    (hB : 0 < B) (hu : l < edge n)
    (sl : Start l) (hr : Licensed (F l) L) (z : Word n) :
    ((traffic A (F l) (F n) z).card:ℝ) * (purse n:ℝ)^430 ≤
      36*L*(2048*(8*L+1))*tempo (desk n).width := by
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (far_count (scale h hB) hh.licence hu sl hr A z)) (by positivity)).trans
  unfold stale
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.small (by decide : 433 ≤ 999))
    (by positivity : 0 ≤ (36:ℝ)*L*(2048*(8*L+1))))
  exact le_of_eq (by ring)

lemma single_price (h : Ready n K L B) (hf : Coherent A K C L b₀ B F)
    (sn : Start n) (hb : 0 < b₀) (hB : 0 < B) (hl : l ∈ recent n) (z : Word n) :
    ((traffic A (F l) (F n) z).card:ℝ) ≤
      base L b₀ * tempo (desk n).width / (purse n:ℝ)^430 +
      if l+run l = n then levy L b₀ * tempo (desk n).width * 2 else 0 := by
  have hc := h.clock_pos
  have hd : (0:ℝ) < purse n := by exact_mod_cast purse_pos n
  have hp := base_nonneg L hb
  have hq := levy_nonneg L hb
  have he : 0 ≤ (if l+run l = n then levy L b₀ * tempo (desk n).width * 2 else 0) := by
    split <;> positivity
  rcases (traffic A (F l) (F n) z).eq_empty_or_nonempty with ht|⟨y,hy⟩
  · rw [ht,card_empty,Nat.cast_zero]; positivity
  obtain ⟨_,sl,hr⟩ := hf.active (mem_filter.mp hy).1
  obtain ⟨_,hu⟩ := mem_Ico.mp (mem_filter.mp hl).1
  have hh := hf.at_start h sn
  rcases lt_or_ge l (edge n) with hw|hw
  · apply le_add_of_le_of_nonneg _ he
    rw [le_div_iff₀ (by positivity)]
    exact (far_price h hh hB hw sl hr.licence z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hq) hc.le)
  have ht := patrol_mem.mpr (show Near l n ∧ Start l ∧ Licensed (F l) L from
    ⟨⟨hw,hu⟩,sl,hr.licence⟩)
  split
  · rename_i he
    exact le_add_of_nonneg_of_le (by positivity) (adjacent h hh sn ht hb he z)
  rename_i hd'
  rw [add_zero,le_div_iff₀ (by positivity)]
  exact (separated h hh sn ht hb hd' z).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) hc.le)

lemma at_most_one (n : ℕ) :
    ((recent n).filter (fun l => l+run l=n)).card ≤ 1 := by
  apply card_le_one.mpr
  intro l hl k hk
  obtain ⟨hl,el⟩ := mem_filter.mp hl
  obtain ⟨hk,ek⟩ := mem_filter.mp hk
  obtain ⟨ha,sl⟩ := mem_filter.mp hl
  obtain ⟨hb,sk⟩ := mem_filter.mp hk
  have hi := (mem_Ico.mp ha).2
  have hj := (mem_Ico.mp hb).2
  rcases lt_trichotomy l k with h|h|h
  · have := spaced sl sk h; omega
  · exact h
  have := spaced sk sl h; omega

lemma group_price (h : Ready n K L B) (hf : Coherent A K C L b₀ B F)
    (sn : Start n) (hb : 0 < b₀) (hB : 0 < B) (z : Word n) :
    (∑ l ∈ recent n, ((traffic A (F l) (F n) z).card:ℝ)) ≤
      (base L b₀ + 2*levy L b₀)*tempo (desk n).width := by
  have hc := h.clock_pos
  have hd : (0:ℝ) < purse n := by exact_mod_cast purse_pos n
  have hp := base_nonneg L hb
  have hq := levy_nonneg L hb
  apply (sum_le_sum (fun _ hl => single_price h hf sn hb hB hl z)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hi : ((recent n).card:ℝ) ≤ (purse n:ℝ)^430 := by exact_mod_cast recent_size h.old
  have hj : (((recent n).filter (fun l => l+run l=n)).card:ℝ) ≤ 1 := by
    exact_mod_cast at_most_one n
  apply (add_le_add (mul_le_mul_of_nonneg_right hi (by positivity))
    (mul_le_mul_of_nonneg_right hj (by positivity))).trans
  rw [mul_div_cancel₀ _ (by positivity : (purse n:ℝ)^430 ≠ 0)]
  exact le_of_eq (by ring)

end Erdos749.Narrows
