import Erdos749.EstuaryLoss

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

variable {S : Set ℕ} {η : ℝ}

lemma Periodic.complete (h : Periodic S η j) :
    (miss S (3*4^(j+1)):ℝ) ≤ miss S (3*4^j) + η*(9*4^j) := by
  obtain ⟨n,hn,W,hW,hs⟩ := h
  have he : 9*4^(j-n)*4^n = 9*4^j := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hn]
  have ht := miss_batch S (n:=n) (M:=9*4^(j-n)) (by rw [he,pow_succ];omega) hs
  apply (Nat.cast_le.mpr ht).trans
  push_cast
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (9:ℝ)*4^(j-n))).trans_eq ?_
  have he' : (4:ℝ)^(j-n)*4^n = 4^j := by rw [← pow_add,Nat.sub_add_cancel hn]
  calc
    _ = η*(9*(4^(j-n)*4^n)) := by ring
    _ = _ := by rw [he']

lemma Periodic.partial (h : Periodic S η j) (hp : 0 ≤ η)
    (hl : 3*4^j ≤ N) (hu : N < 3*4^(j+1)) :
    (miss S N:ℝ) ≤ miss S (3*4^j) + η*(N-2*4^j) := by
  obtain ⟨n,hn,W,hW,hs⟩ := h
  let M := (N-3*4^j)/4^n + 1
  have hM : N ≤ 3*4^j+M*4^n := by
    have : N-3*4^j < M*4^n := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4^n)).mp
      (Nat.lt_succ_self ((N-3*4^j)/4^n))
    omega
  have ht := miss_batch S hM (fun t ht ht' => hs t ht (ht'.trans hu))
  have hv : M*4^n+2*4^j ≤ N := by
    dsimp only [M]
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (N-3*4^j) (4^n)
    have := Nat.pow_le_pow_right (by decide : 0 < 4) hn
    omega
  have hv' : (M:ℝ)*4^n ≤ N-2*4^j := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hv
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_add,Nat.cast_mul]
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left hv' hp)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg M)

theorem ordinary (hp : 0 < η) (h : ∀ᶠ j in atTop, Periodic S η j) :
    1-2*η ≤ S.lowerDensity := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 h
  let E : ℝ := miss S (3*4^j)
  have he : ∀ i ≥ j, (miss S (3*4^i):ℝ) ≤ E+η*(3*4^i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ i hi ih =>
      apply (hj i hi).complete.trans
      rw [pow_succ 4 i]
      linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (3*E/η)
  apply lower_from_partial
  filter_upwards [eventually_ge_atTop (3*4^j),eventually_ge_atTop M] with N hN hn
  let i := Nat.log 4 (N/3)
  have h₀ : 4^j ≤ N/3 := by omega
  have hi : j ≤ i := Nat.le_log_of_pow_le (by decide) h₀
  have hl : 3*4^i ≤ N := by
    have := Nat.pow_log_le_self 4 (show N/3 ≠ 0 from (lt_of_lt_of_le
      (by positivity : 0 < 4^j) h₀).ne')
    unfold i;omega
  have hu : N < 3*4^(i+1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (N/3)
    unfold i;omega
  have hlt : 3*E < (N:ℝ)*η := (div_lt_iff₀ hp).mp (hM.trans_le (Nat.cast_le.mpr hn))
  have hmul := mul_le_mul_of_nonneg_left
    (by exact_mod_cast hl : (3:ℝ)*4^i ≤ N) hp.le
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hl
  rw [partial_eq, le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  linarith only [he i hi, (hj i hi).partial hp.le hl hu,hlt,hmul,miss_add S N]

theorem density (ha : Roof K A) (hf : Coherent A K C L b₀ B F)
    (hk : 1 ≤ k) (hw : ∀ᶠ n in atTop, k ≤ w n) :
    1-2*shade k ≤ (garden w A F + garden w A F).lowerDensity :=
  ordinary (exp_pos _) (periods ha hf hk hw)

end Erdos749.Estuary
