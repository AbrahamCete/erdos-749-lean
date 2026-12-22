import Erdos749.GlacierDensity

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Choose a genuinely growing pattern and diameter scale at once. The
large-probe test still works for exponential coefficient alphabets.
-/

def snow (m : ℕ) := 2^(m^2)

lemma downhill (hm : 1 ≤ m) : 2 ≤ snow m := by
  exact Nat.le_pow (by positivity)

lemma above (hm : 1 ≤ m) : m+1 ≤ snow m :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith : m ≤ m^2))

lemma strain (hm : 1 ≤ m) : factors m (2^m) (snow m) ≤ snow m ^ 16 := by
  have ht := downhill hm
  have hu := above hm
  have he : (2^m+1)^((m+1)*2) ≤ snow m ^ 8 := by
    refine le_trans (Nat.pow_le_pow_left (show 2^m+1 ≤ 2^(m+1) by
      rw [pow_succ]; have := Nat.two_pow_pos m; omega) _) ?_
    unfold snow
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hl : loss m (2^m) (snow m) ≤ snow m ^ 11 := by
    rw [loss,show 11=8+3 by decide,pow_add]
    refine Nat.mul_le_mul he ?_
    have hw : 2*snow m+1 ≤ 4*snow m := by omega
    exact hw.trans ((Nat.mul_le_mul_right _ (show 4 ≤ snow m^2 by nlinarith)).trans_eq
      (pow_succ _ 2).symm)
  have hh : m + 2*(m+1)*loss m (2^m) (snow m) ≤ snow m^13 + snow m^13 := by
    refine Nat.add_le_add (le_trans (show m ≤ snow m by omega) (Nat.le_pow (by decide))) ?_
    rw [show 13=2+11 by decide,pow_add,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul ht hu) hl
  have hf : snow m^13 + snow m^13 ≤ snow m^14 := by
    rw [← two_mul, pow_succ _ 13, mul_comm 2]
    exact Nat.mul_le_mul_left _ ht
  exact hh.trans (hf.trans (Nat.pow_le_pow_right (by omega) (by decide)))

lemma budget (hm : 1 ≤ m) (hu' : u ≤ snow m)
    (hp : j+34 ≤ p) :
    (factors m (2^m) (snow m))^2 * (u*snow m*snow m^j) ≤ snow m^p := by
  have hs := downhill hm
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (strain hm) _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu'))).trans ?_
  rw [← pow_mul,← sq,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma slope_choice {α η : ℝ} (ha : 0 < α) (he : 0 < η) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ m : ℕ, 1 ≤ m →
      (m:ℝ) * (m+m+m:ℕ) ≤ α * log (↑(snow m ^ j : ℕ):ℝ) ∧
      1 ≤ η * log (↑(snow m ^ j : ℕ):ℝ) := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨j,hj⟩ := exists_nat_gt (max (3/(α*log 2)) (1/(η*log 2)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hj
  have hp : (0:ℝ) < j := lt_trans (by positivity) h₂
  rw [div_lt_iff₀ (by positivity)] at h₁ h₂
  refine ⟨j,Nat.cast_pos.mp hp,fun m hm => ?_⟩
  have hw : 1 ≤ (m:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hm)
  unfold snow
  push_cast
  rw [Real.log_pow,Real.log_pow]
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁.le (sq_nonneg (m:ℝ))]
  · linarith only [hw,mul_le_mul_of_nonneg_right h₂.le (sq_nonneg (m:ℝ))]

end Erdos749.Glacier
