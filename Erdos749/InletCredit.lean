import Erdos749.InletEclipse

/-! A telescoping bound across the clock changes. The cost of the
exceptional windows up to bit n is proportional to n^(1/1002),
without a factor for the number of renewals. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

def unitCost (e : ℕ) := 2^(1001*e)
def reserve (s e : ℕ) := 2^1034*amp e + s / unitCost e
def credit (s : ℕ) := 1024*reserve s (epoch s)

lemma units (e : ℕ) : amp e * unitCost e = scale e := by
  rw [amp,unitCost,scale,← pow_add,show e+1001*e=1002*e by omega]

lemma reserve_upper (h : Window e s) : reserve s e ≤ (2^1034+2^1032)*amp e := by
  rw [reserve,add_mul]
  apply Nat.add_le_add_left
  apply Nat.le_of_lt
  rw [Nat.div_lt_iff_lt_mul (show 0 < unitCost e from Nat.two_pow_pos _),mul_assoc,units]
  exact h.hi

lemma reserve_step (s e : ℕ) :
    reserve s e + amp e/4 ≤ reserve (s+span e+rest e) e := by
  rw [reserve,reserve,add_assoc]
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (show 0 < unitCost e from Nat.two_pow_pos _),add_mul]
  have h₁ := Nat.div_mul_le_self s (unitCost e)
  have h₂ : amp e/4*unitCost e ≤ span e := by
    rw [span, Nat.le_div_iff_mul_le (by decide),mul_right_comm,← units]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  omega

lemma reserve_raise (h : Window e s) (ht : e < n) (t : ℕ) :
    reserve s e + amp e/4 ≤ reserve t n := by
  have ha : 2*amp e ≤ amp n := by
    unfold amp
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) ht
  have hh := Nat.mul_le_mul_left (2^1034) ha
  have := reserve_upper h
  rw [show reserve t n=2^1034*amp n+t/unitCost n from rfl]
  have hz : (2^1034+2^1032+1:ℕ) ≤ 2^1034*2 := by omega
  have hx := Nat.mul_le_mul_right (amp e) hz
  rw [add_mul _ 1,one_mul,mul_assoc] at hx
  exact le_trans (Nat.add_le_add (reserve_upper h) (Nat.div_le_self _ 4))
    ((hx.trans hh).trans (Nat.le_add_right ..))

lemma earns (h : Window (epoch s) s) :
    credit s + 129*amp (epoch s) ≤ credit (nextAt s) := by
  have hz : reserve s (epoch s) + amp (epoch s)/4 ≤
      reserve (nextAt s) (epoch (nextAt s)) := by
    rcases (epoch_mono (advance s).le).eq_or_lt with he|he
    · rw [← he]
      exact reserve_step _ _
    · exact reserve_raise h he _
  have := h.comfort.1
  unfold credit
  omega

end Erdos749.Inlet
