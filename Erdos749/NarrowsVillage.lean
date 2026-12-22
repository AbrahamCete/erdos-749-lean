import Erdos749.NarrowsSavings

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

open Packets

def village (A : Set ℕ) (F : Fleet) : Set ℕ := {x | ∃ n, x ∈ house A (F n)}

open Shoal (window_size)
set_option exponentiation.threshold 1024

lemma window_in (si : Start i) (hij : j ≤ i) (hx : x ∈ house A (F i))
    (hy : y ∈ house A (F j)) (he : x+y=t) : i ∈ Shoal.window t := by
  obtain ⟨hl,hu⟩ := extent hx
  have hr := Nat.le_of_dvd (run_pos i) (run_dvd hij)
  have hy' := (extent hy).2.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : j+run j+1 ≤ i+run i+1))
  have ht : 4^i ≤ t := by omega
  have hp := lt_of_lt_of_le (by positivity : 0 < 4^i) ht
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_log_of_pow_le (by decide) ht⟩,si,ht,?_⟩
  apply Nat.log_lt_of_lt_pow hp.ne'
  rw [show i+run i+2=i+run i+1+1 by omega,pow_succ]
  omega

lemma top_cluster (hf : Coherent A K C L b₀ B F) (t : ℕ) :
    sumRep (village A F) t ≤ ∑ i ∈ Shoal.window t,
      2*Packets.ways (house A (F i)) (archive A F (i+1)) t := by
  let V (i : ℕ) := solutions (house A (F i)) (archive A F (i+1)) t
  let U (i : ℕ) := V i ∪ (V i).image Prod.swap
  have aux {x y i j : ℕ} (hij : j ≤ i)
      (hx : x ∈ house A (F i)) (hy : y ∈ house A (F j)) (he : x+y=t) :
      i ∈ Shoal.window t ∧ (x,y) ∈ V i := by
    exact ⟨window_in (hf.active hx).2.1 hij hx hy he, mem_solutions.mpr
      ⟨⟨hx,in_archive.mpr ⟨j,Nat.lt_succ_of_le hij,hy⟩⟩,he⟩⟩
  rw [sumRep_eq]
  refine (by_cover _ _ U ?_).trans (sum_le_sum ?_)
  · rintro ⟨x,y⟩ hz
    obtain ⟨he,⟨i,hx⟩,⟨j,hy⟩⟩ := mem_filter.mp hz
    have he : x+y=t := mem_antidiagonal.mp he
    rcases le_total j i with hij|hij
    · obtain ⟨hm,hz⟩ := aux hij hx hy he
      exact ⟨i,hm,mem_union_left _ hz⟩
    obtain ⟨hm,hz⟩ := aux hij hy hx ((add_comm ..).trans he)
    exact ⟨j,hm,mem_union_right _ (mem_image.mpr ⟨_,hz,rfl⟩)⟩
  intro i _
  exact (card_union_le ..).trans ((Nat.add_le_add le_rfl card_image_le).trans_eq
    (two_mul _).symm)

lemma village_paid (ha : Roof K A) (hf : Coherent A K C L b₀ B F)
    (hL : 0 < L) (hb : 0 < b₀) (hB : 0 < B) (hN : exp 2 ≤ log N) (ht : t ≤ N) :
    (sumRep (village A F) t:ℝ) ≤
      (3*(2*feeTotal K C L b₀)*2^261) * squared (log N) := by
  have hp := fee_pos hL hb K C
  have hs := squared_nonneg hN
  apply (Nat.cast_le.mpr (top_cluster hf t)).trans
  rw [Nat.cast_sum]
  apply le_trans (sum_le_card_nsmul _ _ (2*(feeTotal K C L b₀*(2^261*squared (log N)))) ?_)
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast window_size t :
      ((Shoal.window t).card:ℝ) ≤ 3) (by positivity)).trans_eq (by ring)
  intro i hi
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases (house A (F i)).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h]
    have he : Packets.ways ∅ (archive A F (i+1)) t = 0 :=
      Nat.eq_zero_of_le_zero (FiniteTest.ways_card_left _ _ _)
    rw [he,Nat.cast_zero]; positivity
  obtain ⟨hh,si,_⟩ := hf.active hx
  apply (house_cost hh hf si ha hb hB t).trans
  exact mul_le_mul_of_nonneg_left (hh.save ((mem_filter.mp hi).2.2.1.trans ht)) hp.le

end Erdos749.Narrows
