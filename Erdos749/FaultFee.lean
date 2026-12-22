import Erdos749.FaultEscape

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

/-- Width paid by square-root profiles. This depends on the ordered
cap, not on the ambient horizon. -/
def depth (C : ℕ) := budget C + 3

def Compressed (W : Tower F) (D n : ℕ) :=
  ∀ i, 2^i ≤ n → (labels W i).card ≤ D*2^(n-2^i)

lemma scale_exists (h : 2^depth C ≤ n) :
    ∃ a : ℕ, n/2^depth C ≤ 2^a ∧ 2^(a+budget C+2) ≤ n := by
  let m := Nat.log 2 n
  have hn := lt_of_lt_of_le (by positivity) h
  have hh : depth C ≤ m := Nat.le_log_of_pow_le (by decide) h
  let a := m-(budget C+2)
  have he : a+budget C+2 = m := by unfold depth at hh;unfold a;omega
  refine ⟨a,?_,by rw [he];exact Nat.pow_log_le_self _ hn.ne'⟩
  have hu : n < 2^a*2^depth C := by
    rw [← pow_add,show a+depth C = m+1 by unfold depth;omega]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hu).le

lemma price_at (h : height F ≤ C) (hf : F.Nonempty) (W : Tower F)
    (hu : 2^(a+budget C+2) ≤ n)
    (hc : ∀ i, a ≤ i → i ≤ a+budget C+2 → (labels W i).card ≤ D*2^(n-2^i)) :
    2^(2^a)*F.card < D*2^n := by
  obtain ⟨i,hl,hr,he⟩ := escape h hf W a
  have hi := (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans hu
  apply he.trans_le
  apply le_trans (Nat.mul_le_mul_left _ (hc i hl hr))
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hi]

/-- At fixed cap a bound on each visible alphabet costs a genuine
power, even when imposed only in the last window of geometric widths. -/
theorem power (h : height F ≤ C) (hn : 2^depth C ≤ n) (hc : Compressed W D n) :
    2^(n/2^depth C)*F.card ≤ D*2^n := by
  rcases F.eq_empty_or_nonempty with hF|hF
  · rw [hF,card_empty,mul_zero];exact Nat.zero_le _
  obtain ⟨a,hl,hu⟩ := scale_exists hn
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)).trans
    (price_at h hF W hu (fun i _ hr =>
      hc i ((Nat.pow_le_pow_right (by decide) hr).trans hu))).le

/-- The palette can be data dependent: violating even one of the
profile bounds is unavoidable for every projection tower separately. -/
theorem spread (h : height F ≤ C) (hn : 2^depth C ≤ n)
    (hs : D*2^n < 2^(n/2^depth C)*F.card) (W : Tower F) :
    ∃ i, 2^i ≤ n ∧ D*2^(n-2^i) < (labels W i).card := by
  by_contra! hh
  exact hs.not_ge (power h hn (W:=W) hh)

end Erdos749.Fault
