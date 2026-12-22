import Erdos749.CedarMatch

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Long products whose leading coefficients agree. -/

variable {A B : Finset ℕ}

def value (A : Finset ℕ) (T y : ℕ) := ∏ a ∈ A, (T*a+y)

def term (A : Finset ℕ) (T y i : ℕ) := T^i * mass A i * y^(A.card-i)

lemma expand (A : Finset ℕ) (T y : ℕ) :
    value A T y = ∑ i ∈ range (A.card+1), term A T y i := by
  unfold value
  rw [prod_add (fun a => T*a) (fun _ => y),sum_powerset]
  refine sum_congr rfl fun i _ => ?_
  unfold term mass
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hl,hr⟩ := mem_powersetCard.mp hs
  rw [prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset hl,hr]

lemma base_le (A : Finset ℕ) (T y : ℕ) : y^A.card ≤ value A T y := by
  rw [← prod_const]
  exact prod_le_prod fun a _ => Nat.le_add_left _ _

lemma term_le (ha : A ⊆ range r) (hy : 2*(r+1)*(T*r^2) ≤ y)
    (hi : R < i) (hi' : i ≤ A.card) :
    (r+1)*2^R*term A T y i ≤ y^A.card := by
  have hp : (r+1)*2^R ≤ (2*(r+1))^i := by
    rw [mul_pow,mul_comm (r+1)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi.le)
      (Nat.le_self_pow (by omega) _)
  unfold term
  rw [← mul_assoc,show y^A.card = y^i * y^(A.card-i) by rw [← pow_add,Nat.add_sub_of_le hi']]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul hp
    (Nat.mul_le_mul_left (T^i) (mass_le ha i))).trans ?_)
  rw [pow_mul,← mul_pow T,← mul_pow]
  exact Nat.pow_le_pow_left hy i

lemma Match.close (h : Match r R A B) (hy : 2*(r+1)*(T*r^2) ≤ y) :
    2^R * value A T y ≤ (2^R+1) * value B T y := by
  have hc : A.card ≤ r := (card_le_card h.left).trans_eq (card_range _)
  have he (i) (hi : i ∈ range (A.card+1)) :
      (r+1)*2^R*term A T y i ≤ (r+1)*2^R*term B T y i + value B T y := by
    by_cases hw : i ≤ R
    · simp [term,h.size,h.same i hw]
    apply le_add_left
    exact (term_le h.left hy (not_le.mp hw) (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (h.size.symm ▸ base_le B T y)
  have hh := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum,← expand,h.size,← expand,
    sum_const,card_range,smul_eq_mul] at hh
  have hh' := hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (h.size ▸ hc : B.card ≤ r))) _)
  rw [mul_assoc, mul_assoc (r+1),← mul_add,← add_one_mul] at hh'
  exact Nat.le_of_mul_le_mul_left hh' (by omega)

end Erdos749.Cedar
