import Erdos749.NarrowsInterior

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

variable {E Y Z : Finset ℕ} {uₙ : Mark n} {vₗ : Mark l} {V : Word n}
variable {σ : Table n} {τ : Table l}

def accepts {w : ℕ} (U : Finset (Word w)) (X : Word w) : Finset (Turn w) :=
  (univ.filter fun a : Turn w => X ∈ shift U a) ∪
  (univ.filter fun a : Turn w => X-1 ∈ shift U a)

lemma accepts_cost {U : Finset (Word w)} (h : Shoal.Aperture U) (hd : d+d=w)
    (X : Word w) : (accepts U X).card ≤ 8 :=
  (card_union_le _ _).trans (Nat.add_le_add (few_turns h hd _) (few_turns h hd _))

lemma accepts_mem (hs : Seen σ uₙ (V-y).val) (hn : Mature n)
    (hi : i ∈ sites n) (hg : Guard n i) (hy : y < 4^i) :
    σ (key n (V-y).val) ⟨i,hi⟩ ∈ accepts (ribbon n uₙ i) (top i (grain n i) V) := by
  have hh := hs i hi
  rw [screen,adjust,ite_eq_left hg] at hh
  have he := sum_digit ((mem_sites.mp hi).right hn) V y
  rw [show digit i (grain n i) y = 0 by rw [digit,Nat.div_eq_of_lt hy,Nat.cast_zero],
    zero_add] at he
  rw [he] at hh
  unfold pass at hh
  split at hh
  · rw [Nat.cast_one] at hh
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hh⟩))
  rw [Nat.cast_zero,sub_zero] at hh
  exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hh⟩))

def modes (l : ℕ) (u : Mark n) (V : Word n) (i : ↥(sites n)) :=
  if Tested l n i.val then accepts (ribbon n u i.val) (top i.val (grain n i.val) V)
  else univ

def prizes (l : ℕ) (u : Mark n) (V : Word n) : Finset (Phase n) :=
  Fintype.piFinset (modes l u V)

lemma prize_mem (hs : Seen σ uₙ (V-y).val) (hn : Mature n)
    (hy : y < 4^(l+run l+1)) :
    σ (key n (V-y).val) ∈ prizes l uₙ V := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [modes]
  split
  · rename_i h
    exact accepts_mem hs hn i.property h.1 (hy.trans_le (Nat.pow_le_pow_right (by decide) h.2))
  exact mem_univ _

def credit (l n i : ℕ) := if Tested l n i then grain n i / 2^33 else 0

lemma credit_size (hn : Mature n) (u : Mark n) (V : Word n) (l : ℕ) (i : ↥(sites n)) :
    2^credit l n i.val * (modes l u V i).card ≤ Fintype.card (Turn (grain n i.val)) := by
  rw [credit,modes]
  split
  · apply (Nat.mul_le_mul_left _ (accepts_cost (ribbon_open hn u i.property)
      (half_eq hn i.val) _)).trans
    rw [show 8=2^3 by rfl,← pow_add,Fintype.card_fin]
    apply Nat.pow_le_pow_right (by decide)
    have hh := thick hn i.val
    norm_num at hh ⊢
    omega
  rw [pow_zero,one_mul,card_univ]

def gain (l n : ℕ) := (n-l)/2^40

lemma trial_credit (hn : Mature n) (hd : Long l n) :
    gain l n ≤ ∑ i : ↥(sites n), credit l n i.val := by
  change gain l n ≤ ∑ i ∈ (sites n).attach, credit l n i.val
  rw [Finset.sum_attach]
  have hh : ∑ i ∈ trial l n, grain n i ≤
      ∑ i ∈ sites n, 2^34 * credit l n i := by
    unfold trial
    rw [sum_filter]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [credit]
    split
    · have ht := thick hn i
      norm_num at ht ⊢
      omega
    simp
  rw [← mul_sum] at hh
  have hu := trial_total hn hd
  norm_num [gain] at hh hu ⊢
  omega

lemma prize_cost (hn : Mature n) (hd : Long l n) (u : Mark n) (V : Word n) :
    2^gain l n * (prizes l u V).card ≤ Fintype.card (Phase n) := by
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (trial_credit hn hd))).trans
  unfold Phase prizes
  rw [Fintype.card_pi,Fintype.card_piFinset,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_le_prod fun i _ => credit_size hn u V l i

end Erdos749.Narrows
