import Erdos749.FirBinary

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Fir
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Fix one pool at bit parameter t and reuse its full size at every
smaller octave j. The excess supply at j is exponential in t-j.
-/

def stage (t j : ℕ) := 16384*t*2^j
def height (t : ℕ) := stage t t

lemma lower (ht : 1 ≤ t) : 2^t ≤ height t :=
  Nat.le_mul_of_pos_left _ (by positivity)

lemma tall (ht : 1 ≤ t) : 2 ≤ height t :=
  (Nat.le_self_pow (by omega) _).trans (lower ht)

lemma narrow (ht : 32 ≤ t) : 16384*t < 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ];omega

lemma short (ht : 32 ≤ t) : height t < 2^(2*t) := by
  rw [height,stage,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (narrow ht) (by positivity)

open Real in
theorem prime_count (ht : 32 ≤ t) : 4096*2^t ≤ (height t).primeCounting := by
  let n := height t
  have hn : 2 ≤ n := tall (by omega)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : log ((n:ℝ)+1) ≤ 2*log n := by
    have hu := Real.log_le_log (by linarith : 0 < (n:ℝ)+1)
      (by nlinarith : (n:ℝ)+1 ≤ (n:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at hu
  have he := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have hw : (n:ℝ)*log 2 ≤ ((n.primeCounting:ℝ)+2)*log n := by linarith
  have hu : log (n:ℝ) ≤ 2*t*log 2 := by
    have hx : (n:ℝ) ≤ 2^(2*t) := by exact_mod_cast (short ht).le
    have hh := log_le_log (by linarith : (0:ℝ)<n) hx
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hv : ((8192*2^t:ℕ):ℝ) * ((t:ℝ) * log 2 * 2) ≤
      ((n.primeCounting:ℝ)+2)*((t:ℝ)*log 2 * 2) := by
    have hl := hw.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [show (n:ℝ) = 16384*t*2^t by simp [n,height,stage]] at hl
    push_cast
    linarith only [hl]
  have hi : 8192*2^t ≤ n.primeCounting + 2 := by
    exact_mod_cast le_of_mul_le_mul_right hv (by positivity)
  have h₀ : 0 < 2^t := by positivity
  change _ ≤ n.primeCounting
  omega

def Large (t : ℕ) (T : Finset ℕ) :=
  ∀ p ∈ T, p.Prime ∧ 2^t < p ∧ p ≤ height t

lemma primes (ht : 32 ≤ t) (hn : n ≤ 2048*2^t) :
    ∃ T : Finset ℕ, T.card = n ∧ Large t T := by
  let P := (height t).primesLE
  let U := P \ range (2^t+1)
  have hu : n ≤ U.card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_range,show P.card=(height t).primeCounting from Nat.primesLE_card_eq_primeCounting _]
    have := prime_count ht
    have : 0 < 2^t := by positivity
    omega
  obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr hu
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
  refine ⟨T,hc,fun p hp => ?_⟩
  obtain ⟨hh,hp'⟩ := mem_sdiff.mp (ht hp)
  obtain ⟨hx,hp''⟩ := Nat.mem_primesLE.mp hh
  exact ⟨hp'',lt_of_not_ge (fun h => hp' (mem_range.mpr (Nat.lt_succ_of_le h))),hx⟩

end Erdos749.Fir
