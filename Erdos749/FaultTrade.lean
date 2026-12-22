import Erdos749.FaultRadix

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

/-- A trade between the total input deficiency and the extra bits in
all visible alphabets. Here n counts base-four positions while b and d
are ordinary *binary* bits. -/
theorem trade (h : height F ≤ C)
    (hs : 2^n ≤ 2^b*F.card) (hc : Compressed W (2^d) n) :
    n < (b+d+1)*2^depth C := by
  by_contra! hh
  have hn := (Nat.le_mul_of_pos_left _ (Nat.succ_pos (b+d))).trans hh
  have he : b+d+1 ≤ n/2^depth C := (Nat.le_div_iff_mul_le (by positivity)).mpr hh
  have hp := power h hn hc
  have h₁ := Nat.mul_le_mul_left (2^b) ((Nat.mul_le_mul_right F.card
    (Nat.pow_le_pow_right (by decide : 0 < 2) he)).trans hp)
  rw [← mul_assoc, mul_comm (2^b),mul_assoc, ← mul_assoc (2^b) (2^d),← pow_add] at h₁
  have h₂ := (Nat.mul_le_mul_left _ hs).trans h₁
  exact (Nat.not_lt_of_le (Nat.le_of_mul_le_mul_right h₂ (by positivity)))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem log_trade (h : height F ≤ C)
    (hs : 2^n ≤ 2^b*F.card) (hc : Compressed W (2^d) n) (hn : b+d+1 ≤ n) :
    Nat.log 2 (n/(b+d+1)) <
      (Nat.log 2 C+1)*(2*(Nat.log 2 C+3)+2)+9 := by
  have hh : n/(b+d+1) < 2^depth C :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr ((trade h hs hc).trans_eq (mul_comm ..))
  exact Nat.log_lt_of_lt_pow (by
    exact (Nat.div_pos hn (by omega)).ne') hh

/-- At every tail cut a low-rate code is allowed a *different*
table. There is no prefix agreement requirement between those tables. -/
def Encoded (F : Finset ℕ) (n d : ℕ) :=
  ∀ i, 2^i ≤ n → (residues F (n-2^i)).card ≤ 2^d*2^(n-2^i)

theorem encoded_trade (h : height F ≤ C) (hF : F ⊆ range (4^n))
    (hs : 2^n ≤ 2^b*F.card) (hc : Encoded F n d) :
    n < (b+d+1)*2^depth C :=
  trade h hs (W:=low hF) hc

/-- At any near-square-root cut, a cap C requires at least one
large visible alphabet for *every* order of the hidden digits. -/
theorem exposure (h : height F ≤ C) (hs : 2^n ≤ 2^b*F.card)
    (hn : (b+d+1)*2^depth C ≤ n) (W : Tower F) :
    ∃ i, 2^i ≤ n ∧ 2^(d+(n-2^i)) < (labels W i).card := by
  by_contra! hh
  apply hn.not_gt
  exact trade h hs (W:=W) (d:=d) (fun i hi => by rw [← pow_add];exact hh i hi)

end Erdos749.Fault
