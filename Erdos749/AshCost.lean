import Erdos749.AshRangeSum

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Read the full residue alphabet as a smooth radix with 2k columns.
Coefficients and entries both lie in the same multiplicative monoid.
-/

variable {S : Finset ℕ}

lemma price {ι : Type} (T : Finset ι) (g : ι → ℕ)
    (hg : ∀ i, Short L 1 (g i)) : Short L T.card (∑ i ∈ T, g i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[],by constructor <;> simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi,add_comm (g i)]
    exact ih.add (hg _)

lemma tally (h : Cards S L 1 m) (hl : L ≤ 2^l)
    (a : Access k L) {v : Fin k → ℕ} (hv : ∀ i, v i ∈ S) :
    Short L k (word a v) ∧ word a v ≤ 2^(m+l+k) := by
  constructor
  · have hh (i : Fin k) : Short L 1 ((a i).val * v i) := by
      have hs := (h _ (hv i)).1
      rcases lt_or_ge (a i).val 2 with he|he
      · rcases (by omega : (a i).val=0 ∨ (a i).val=1) with hz|ho
        · rw [hz,zero_mul]
          exact ⟨[],by constructor <;> simp⟩
        · simpa only [ho,one_mul] using hs
      exact hs.factor (Smooth.single he (a i).isLt.le)
    simpa [word] using price univ _ hh
  · have hh (i : Fin k) : (a i).val * v i ≤ 2^(m+l) := by
      rw [pow_add,mul_comm]
      exact Nat.mul_le_mul (h _ (hv i)).2 ((a i).isLt.le.trans hl)
    have he := sum_le_sum (s:=univ) (fun i _ => hh i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
    rw [pow_add _ _ k,mul_comm]
    exact he.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

theorem exchange [NeZero L] [NeZero M] (h : Cards S L 1 m) (hl : L ≤ 2^l)
    (hs : Smooth L M) (hg : 2^g ≤ M) {δ : ℝ} (hd : δ ≤ 1/4) (hm : Mix k L M S δ) :
    Radix L g (2*k) (m+l+k+1) M := by
  obtain ⟨a,ha⟩ := reach hd hm
  refine ⟨hs,hg,fun b => ?_⟩
  obtain ⟨v,w,hv,hw,he⟩ := ha b
  obtain ⟨hs,hu⟩ := tally h hl a hv
  obtain ⟨hs',hu'⟩ := tally h hl a hw
  exact ⟨_,by rw [pow_succ];exact (Nat.add_le_add hu hu').trans_eq (by ring),
    by rw [two_mul];exact hs.add hs',he⟩

end Erdos749.Ash
