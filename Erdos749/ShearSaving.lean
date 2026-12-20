import Erdos749.ShearHash

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! Multiply the row savings, allowing one exceptional prime divisor
of the chosen minor. -/

variable {N k l a b c s t : ℕ}

lemma prod_radix (k) : ∏ i ∈ range k, radix i = res k := by
  induction k with
  | zero => norm_num [res]
  | succ k ih => rw [prod_range_succ, ih, res_step, mul_comm]

lemma saving_prod (h : l ≤ k) (hn : k ≤ N) :
    res l ^ 2 * ∏ i ∈ range N, (if i ∈ Ico l k then radix i ^ 2 else 1) = res k ^ 2 := by
  have he : (range N).filter (· ∈ Ico l k) = Ico l k := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← prod_filter,he,prod_pow,← mul_pow,← prod_radix,← prod_radix]
  exact congrArg (· ^ 2) (prod_range_mul_prod_Ico radix h)

lemma one_loss (hs : s < l) (ht : t < l) (hm : minor a b c s t ≠ 0) (k) :
    ∃ e, ∀ i ∈ Ico l k, i ≠ e →
      (minor a b c s t : ZMod (modulus i)) ≠ 0 := by
  by_cases hh : ∃ e ∈ Ico l k, (minor a b c s t : ZMod (modulus e)) = 0
  · obtain ⟨e,he,hx⟩ := hh
    exact ⟨e,fun i hi hn hv => hn (minor_exception hs ht hm
      (mem_Ico.mp hi).1 (mem_Ico.mp he).1 hv hx)⟩
  · exact ⟨0,fun i hi _ hv => hh ⟨i,hi,hv⟩⟩

lemma row_budget {e : ℕ} (hs : s < l) (ht : t < l)
    (he : ∀ i ∈ Ico l k, i ≠ e → (minor a b c s t : ZMod (modulus i)) ≠ 0) (i) :
    (rowEvent k l a b c i).card * (if i ∈ Ico l k then radix i ^ 2 else 1) ≤
      Fintype.card (Row i) * (if i = e then 2^(4*k) else 1) := by
  by_cases hi : i ∈ Ico l k
  · obtain ⟨hl,hk⟩ := mem_Ico.mp hi
    rw [rowEvent,ite_eq_left hi,ite_eq_left hi]
    by_cases hx : i = e
    · rw [ite_eq_left hx]
      apply Nat.mul_le_mul (card_le_univ _)
      rw [radix,← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [ite_eq_right hx,mul_one]
    exact row_saving (hs.trans_le hl) (ht.trans_le hl) (he i hi hx)
  · rw [rowEvent,ite_eq_right hi,ite_eq_right hi,card_univ,mul_one]
    apply Nat.le_mul_of_pos_right
    split <;> positivity

theorem hash_saving (hn : k ≤ N) (hl : l ≤ k)
    (hs : s < l) (ht : t < l) (hm : minor a b c s t ≠ 0) :
    (event N k l a b c).card * res k ^ 2 ≤
      Fintype.card (Draw N) * (2^(4*k) * res l ^ 2) := by
  obtain ⟨e,he⟩ := one_loss hs ht hm k
  have hh := Finset.prod_le_prod (s := range N) (fun i _ => row_budget hs ht he i)
  rw [prod_mul_distrib,prod_mul_distrib,← event_card,← draw_card,prod_ite_eq'] at hh
  have ht' : (if e ∈ range N then (2:ℕ)^(4*k) else 1) ≤ 2^(4*k) := by
    split; exact le_rfl; exact Nat.one_le_pow _ _ (by norm_num)
  rw [← saving_prod hl hn]
  exact le_trans (le_of_eq (by ring : _ =
      ((event N k l a b c).card * ∏ i ∈ range N, (if i ∈ Ico l k then radix i ^ 2 else 1)) *
        res l ^ 2))
    (le_trans (Nat.mul_le_mul_right _ (hh.trans (Nat.mul_le_mul_left _ ht'))) (le_of_eq (by ring)))

end Erdos749.Shear
