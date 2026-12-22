import Erdos749.NarrowsScale

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

lemma tone_next (h : Mature n) (gl : Start l) (hl : l+run l = n) : tone n ≠ tone l := by
  have lt : l < n := by have := run_pos l; omega
  have hh : n/run l = l/run l + 1 := by rw [← hl,Nat.add_div_right _ (run_pos _)]
  have he : n/run n % 2 = n/run l % 2 := by
    rcases (epoch_mono lt.le).eq_or_lt with ha|ha
    · simp [run,bits,ha]
    have hn : n = 2^epoch n := by
      have hq : run l ∣ 2^epoch n := pow_dvd_pow _ (by unfold bits; omega)
      have := step gl hq ((epoch_gt l).trans_le (Nat.pow_le_pow_right (by decide) ha))
      exact le_antisymm (by omega) (epoch_le h.positive)
    have even (m : ℕ) (hm : m ≤ n) : n/run m % 2 = 0 := by
      suffices 2 ∣ n / run m from Nat.mod_eq_zero_of_dvd this
      apply (Nat.dvd_div_iff_mul_dvd (show run m ∣ n by
        conv_rhs => rw [hn]
        apply pow_dvd_pow
        have := epoch_mono hm; unfold bits; omega)).mpr
      rw [run,← pow_succ]
      conv_rhs => rw [hn]
      apply pow_dvd_pow
      have := epoch_mono hm
      have := h.late
      unfold bits at *
      omega
    rw [even n le_rfl,even l lt.le]
  intro eq
  have := congrArg Fin.val eq
  simp only [tone,he,hh] at this
  omega

lemma past_run (h : Mature n) (hl : (lane n).a ≤ l) : purse n ^ 600 ∣ run l := by
  rw [purse,← pow_mul,run]
  apply pow_dvd_pow
  have ht := h.old_epoch hl
  have hd := h.late
  have hs := h.slow
  unfold bits power at *
  omega

lemma Mature.budget (h : Mature n) : n < purse n ^ 1030 := by
  rw [purse,← pow_mul]
  apply (epoch_gt n).trans_le
  have hh := h.late
  exact Nat.pow_le_pow_right (by decide) (by unfold bits at *; omega)

lemma run_half (h : Mature n) : 2*run n ∣ pitch n := by
  rw [mul_comm,run,← pow_succ]
  apply pow_dvd_pow
  have hs := h.slow
  have hd := h.late
  unfold bits power at *
  omega

lemma run_low (h : Mature n) : run n ∣ (lane n).a := by
  rw [h.low]
  exact dvd_mul_of_dvd_right ((dvd_mul_left _ 2).trans (run_half h)) _

lemma run_high (h : Mature n) : run n ∣ (lane n).b := by
  have hh := align (slot n - Timber.lag)
  apply dvd_trans _ hh
  apply pow_dvd_pow
  have hu := epoch_lower h.high
  have hb := band_mono (lane n).right
  rw [high_def] at hu hb
  have hs := h.slow
  have hd := h.late
  change 700*bits n ≤ power (edge n)
  unfold bits power at *
  omega

/-- A common counting budget for all previous starts still reaching
the body. Older clusters will be charged together, not individually. -/
def recent (n : ℕ) :=
  (Ico (lane n).a n).filter Start

set_option exponentiation.threshold 2048 in
lemma recent_size (h : Mature n) : (recent n).card ≤ purse n ^ 430 := by
  let v := purse n ^ 600
  apply le_trans (b := (range (purse n ^ 430)).card) _ (card_range _).le
  apply card_le_card_of_injOn (fun l => l/v)
  · intro l hl
    obtain ⟨hl,hs⟩ := mem_filter.mp hl
    obtain ⟨ha,hb⟩ := mem_Ico.mp hl
    rw [SetLike.mem_coe,mem_range,Nat.div_lt_iff_lt_mul
      (show 0 < v by unfold v; exact pow_pos (purse_pos n) _)]
    unfold v
    rw [← pow_add]
    exact hb.trans h.budget
  · intro l hl m hm he
    have help (k) (hk : k ∈ recent n) : k/v*v = k :=
      Nat.div_mul_cancel ((past_run h (mem_Ico.mp (mem_filter.mp hk).1).1).trans
        (mem_filter.mp hk).2)
    exact (help _ hl).symm.trans ((congrArg (· * v) he).trans (help _ hm))

end Erdos749.Narrows
