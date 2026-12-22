import Erdos749.EstuaryCatch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ} {w w' : ℕ → ℕ}
open Shoal (attic Roof)

lemma ringlet_size (ha : Roof K A) (hf : Coherent A K C L b₀ B F)
    (hw : ∀ n ≤ j, 384*C*K*w n ≤ M) :
    2*(ringlet (garden w A F) j).card ≤ M*2^j := by
  let U := (Shoal.window (4^j)).filter fun n => Ready n K L B
  let V (n : ℕ) := catchment (w n) j A (F n)
  have hc : (ringlet (garden w A F) j).card ≤ ∑ n ∈ U, (V n).card := by
    apply by_cover
    intro x hx
    obtain ⟨hl,n,hx⟩ := mem_filter.mp hx
    obtain ⟨hu,hv⟩ := mem_Ico.mp hl
    obtain ⟨hr,hs,_⟩ := hf.active (plot_house _ _ _ hx)
    exact ⟨n,mem_filter.mpr ⟨plot_window hs hx hu hv,hr⟩,into_catchment hx hv⟩
  have hc' : U.card ≤ 3 := (card_filter_le ..).trans (Shoal.window_size _)
  have hh : 6*(ringlet (garden w A F) j).card ≤ 3*(M*2^j) := by
    refine (Nat.mul_le_mul_left 6 hc).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (M*2^j) ?_).trans ?_
    swap
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hc'
    intro n hn
    obtain ⟨hs,hr⟩ := mem_filter.mp hn
    have sn := (mem_filter.mp hs).2.1
    have hj : n ≤ j := by
      have hh := (mem_Icc.mp (mem_filter.mp hs).1).2
      rwa [Nat.log_pow (by decide)] at hh
    refine (Nat.mul_le_mul_left 6 (catchment_size ha hr.old (hf.at_start hr sn) hj (w n))).trans ?_
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (2^j) (hw n hj))
  omega

lemma extend (S : Set ℕ) (j : ℕ) :
    (box S (4^(j+1))).card ≤ (box S (4^j)).card + (ringlet S j).card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x hx
  obtain ⟨hu,hx'⟩ := mem_box.mp hx
  rcases lt_or_ge x (4^j) with hl|hl
  · exact mem_union_left _ (mem_box.mpr ⟨hl,hx'⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,hx'⟩)

lemma up_to (ha : Roof K A) (hf : Coherent A K C L b₀ B F)
    (hw : ∀ n < j, 384*C*K*w n ≤ M) :
    2*(box (garden w A F) (4^j)).card ≤ M*2^j := by
  induction j with
  | zero =>
    have hh : box (garden w A F) (4^0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨he,n,hn⟩ := mem_box.mp hx
      have hu := (Narrows.extent (plot_house _ _ _ hn)).1
      have : 0 < 4^n := by positivity
      rw [pow_zero] at he
      omega
    rw [hh,card_empty];simp
  | succ j ih =>
    have h₁ := ih fun n hn => hw n (by omega)
    have h₂ := ringlet_size ha hf (j:=j) (w:=w) (M:=M) (fun n hn => hw n (by omega))
    have h₃ := extend (garden w A F) j
    rw [pow_succ 2,← mul_assoc]
    omega

/-- Prefix bound with an arbitrary budget for each active length. The
budget comparison need not be monotone in the outer cutoff. -/
theorem thin (ha : Roof K A) (hf : Coherent A K C L b₀ B F)
    (hw : ∀ n, 4^n ≤ N → 384*C*K*w n ≤ M) :
    preCount (garden w A F) N ≤ (M:ℝ)*√N := by
  by_cases hN : N = 0
  · simp [hN,preCount,box]
  let j := Nat.log 4 N
  have hh : 4^j ≤ N := Nat.pow_log_le_self _ hN
  have hx : N < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hs : (2:ℝ)^j ≤ √(N:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact_mod_cast hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg M))
  have hd := up_to ha hf (j:=j+1) (w:=w) (M:=M) (fun n hn =>
    hw n ((Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)).trans hh))
  have hb : (box (garden w A F) N).card ≤ (box (garden w A F) (4^(j+1))).card :=
    card_le_card (filter_subset_filter _ (range_mono hx.le))
  rw [pow_succ 2,← mul_assoc] at hd
  unfold preCount
  exact_mod_cast (by omega : (box (garden w A F) N).card ≤ M*2^j)

end Erdos749.Estuary
