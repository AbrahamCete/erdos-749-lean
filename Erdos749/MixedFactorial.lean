import Erdos749.MixedFold

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Interpolation requires one factorial tail. Constants are deliberately
generous: k is the comparison scale, not a sharp leading constant.
-/

variable {P p s k A B L K d m h : ℕ}

variable {u : ℕ}

lemma factorial_tail (hk : 256 ≤ k) (hu : 0 < u) (hp : p ≤ (k*u)^(68*k)) :
    4*p^2*k^(768*k) < (1024*k).factorial*u^(1024*k) := by
  have hk₀ : 0 < k := by omega
  have ha : 4*(k^(68*k))^2*k^(768*k) < (1024*k).factorial := by
    calc
      _ < k * (k^(68*k))^2 * k^(768*k) := by gcongr; omega
      _ = k^(1+68*k*2+768*k) := by rw [pow_add,pow_add,pow_one,pow_mul k (68*k)]
      _ ≤ k^(1023*k) := Nat.pow_le_pow_right hk₀ (by omega)
      _ ≤ (1024*k+1-1023*k)^(1023*k) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (1024*k).descFactorial (1023*k) := Nat.pow_sub_le_descFactorial _ _
      _ ≤ (1024*k-1023*k).factorial * (1024*k).descFactorial (1023*k) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = _ := Nat.factorial_mul_descFactorial (by omega)
  calc
    _ ≤ 4*((k*u)^(68*k))^2*k^(768*k) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    _ = 4*(k^(68*k))^2*k^(768*k)*u^(68*k*2) := by rw [mul_pow k u,pow_mul u (68*k)]; ring
    _ < (1024*k).factorial*u^(68*k*2) := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (by omega))

lemma choose_test (hp : 0 < p) (hd : d^4*u^4 ≤ k^3*p^4)
    (hh : 4*p^2*k^(768*k) < (1024*k).factorial*u^(1024*k)) :
    4*p^2*d.choose (1024*k) < p^(1024*k) := by
  let h := 1024*k
  have ht : h.factorial*d.choose h*u^h ≤ k^(768*k)*p^h := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    refine (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)).trans ?_
    dsimp [h]
    rw [show 1024*k=4*(256*k) by ring, show 768*k=3*(256*k) by ring,
      pow_mul d, pow_mul u 4, pow_mul k 3, pow_mul p 4, ← mul_pow (d^4) (u^4), ← mul_pow (k^3) (p^4)]
    exact Nat.pow_le_pow_left hd _
  apply Nat.lt_of_mul_lt_mul_left (a := h.factorial*u^h)
  calc
    _ = 4*p^2*(h.factorial*d.choose h*u^h) := by change _ * (4*p^2*d.choose h) = _; ring
    _ ≤ 4*p^2*(k^(768*k)*p^h) := Nat.mul_le_mul_left _ ht
    _ = 4*p^2*k^(768*k)*p^h := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hh (by positivity)

lemma scale_prime (h : 4*K ≤ P) (hK : 0 < K) :
    ∃ p, p.Prime ∧ 2 < p ∧ K*p ≤ P ∧ P ≤ 2*K*p := by
  have hh : 2 ≤ P/(2*K) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (P/(2*K)) (by omega)
  refine ⟨p,hp,by omega,?_,?_⟩
  · have hl := Nat.mul_le_mul_left K h₂
    exact hl.trans ((le_of_eq (by ring)).trans (Nat.mul_div_le P (2*K)))
  · exact (Nat.lt_mul_div_succ P (by positivity : 0 < 2*K)).le.trans
      (Nat.mul_le_mul_left _ h₁)

end Erdos749.Mixed
