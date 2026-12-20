import Erdos749.HarborLottery
import Erdos749.HarborLogWindow

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}
variable {k C Q v : ℕ} {a b B η : ℝ}

lemma word_card (n : ℕ) : Fintype.card (Word n) = 4^n := ZMod.card _

lemma word_budget (n : ℕ) : (Fintype.card (Word n) : ℝ) ≤ exp (10*n) := by
  rw [word_card, Nat.cast_pow, Nat.cast_ofNat, ← exp_log (by norm_num : (0:ℝ) < 4),
    ← exp_nat_mul]
  apply exp_le_exp.mpr
  nlinarith [log_four.2]

lemma word_mass (he : 2^n ≤ Q*v) :
    (k:ℝ)^2 ≤ (Q:ℝ)^2 * mean (Word n) k v := by
  have ha : (2:ℝ)^n ≤ Q*(v:ℝ) := by exact_mod_cast he
  rw [mean_eq, word_card, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
    (sq_nonneg (k:ℝ))
  rw [← pow_mul, mul_comm n 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num] at hh
  nlinarith

lemma sufficient (he : 2^n ≤ Q*v) (hk : 0 < k) (hQ : 0 < Q)
    (hη : 0 < η) (h : 4*C*(Q:ℝ)^2 ≤ η*k^2) :
    0 < mean (Word n) k v ∧ 4*C ≤ η * mean (Word n) k v := by
  have hh := word_mass (k := k) he
  refine ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hh) (sq_nonneg _), ?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Q:ℝ)^2)
  nlinarith [mul_le_mul_of_nonneg_left hh hη.le]

lemma fits (h : (S.card : ℝ) ≤ 34*(k:ℝ)*2^n)
    (h' : 34*k ≤ 2^(n/5000)) : Sized n {S} (∅ : Finset (Finset (Word n))) := by
  refine ⟨by simpa using (Nat.one_le_two_pow : 1 ≤ 2^(n/14)),by simp,?_,by simp⟩
  intro s hs
  obtain rfl := mem_singleton.mp hs
  rw [add_comm, pow_add]
  have hw : s.card ≤ 34*k*2^n := by exact_mod_cast h
  exact hw.trans (Nat.mul_le_mul_right _ h')

lemma demand_bound (hk : 0 < k) (h : (S.card : ℝ) ≤ 34*(k:ℝ)*2^n) :
    demand n S ≤ 34*k := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply max_le _ ((div_le_iff₀ (by positivity)).mpr h)
  apply le_trans (b := 1)
  · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  · linarith

lemma sqrt_bill {x : ℝ} (hx : 1 < x) : √x ≤ 2*tempo x := by
  rw [tempo, ← mul_div_assoc, le_div_iff₀ (log_pos hx)]
  have hp : 0 < x := by linarith
  have hh := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
  rw [log_sqrt hp.le] at hh
  nlinarith [sq_sqrt hp.le, sqrt_nonneg x]


lemma lottery_safe {Ω : Type} [Fintype Ω] {X : Word n → Ω → ℝ}
    (hn : 1 < (n:ℝ)) (hb : 0 < b) (ha : 0 ≤ a) (hu : a ≤ √(n:ℝ))
    (h : ∀ z, Light (X z) b a) :
    Safe (fun w => ∀ z, X z w ≤ (2+40*b)*tempo n) (1/8) := by
  have he : exp (log n / 2) * a ≤ n := by
    rw [exp_half, exp_log (by linarith : 0 < (n:ℝ))]
    nlinarith [sq_sqrt (by positivity : 0 ≤ (n:ℝ)), sqrt_nonneg (n:ℝ)]
  have hs := exponential_menu hn.le univ (by rw [card_univ]; exact word_budget n)
    (fun z w => X z w ≤ (1+20*b)*n/(log n/2))
    (fun z _ => tail_budget (by exact div_pos (log_pos hn) (by norm_num)) hb (h z) ha he)
  apply hs.mono
  intro w hw z
  exact (hw z (mem_univ _)).trans (le_of_eq (by unfold tempo; ring))

end Erdos749.Harbor
