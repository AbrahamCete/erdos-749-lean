import Erdos749.Packet
import Mathlib.NumberTheory.Bertrand

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets

/-!
Choose successive primes just above a rational power. All estimates
are integer inequalities, with no unspecified dependence on the stage.
-/

theorem prime_between_powers {p h : ℕ} (hp : 0 < p) (hh : 0 < h) :
    ∃ q : ℕ, q.Prime ∧ p^(h+1) < q^h ∧ q^h ≤ 4^h*p^(h+1) := by
  let M := p^(h+1)
  have he : ∃ n : ℕ, M < n^h := ⟨M+1, lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_self_pow hh.ne' _)⟩
  let n := Nat.find he
  have hn : M < n^h := Nat.find_spec he
  have hn' : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_pow hh.ne'] at hn
    omega
  have hs : (n-1)^h ≤ M := not_lt.mp (Nat.find_min he (Nat.sub_lt hn' (by norm_num)))
  have ht : 1 < n := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle h
    simp at this
    have hm : 0 < M := by unfold M; positivity
    omega
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul n hn'.ne'
  refine ⟨q,hq,hn.trans (Nat.pow_lt_pow_left h₁ hh.ne'),?_⟩
  calc
    _ ≤ (4*(n-1))^h := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs

def degree (h : ℕ) := 2*h+4
def base (h K : ℕ) := 4*(4*K)^(degree h) + K+6

lemma degree_gt (h : ℕ) : 2 < degree h := by unfold degree; omega
lemma degree_even (h : ℕ) : Even (degree h) := ⟨h+2,by unfold degree; omega⟩

lemma prime_growth {h K p q : ℕ} (hb : (base h K)^h < p)
    (hpq : p^(h+1) < q^h) :
    base h K * p < q := by
  by_contra! he
  have ht := Nat.pow_le_pow_left he h
  rw [mul_pow] at ht
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hb
  have hh' := Nat.mul_lt_mul_of_pos_right hb (show 0 < p^h by positivity)
  rw [pow_succ] at hpq
  linarith only [ht,hpq,hh']

lemma prime_bounds {h K p q : ℕ} (hb : (base h K)^h < p)
    (hpq : p^(h+1) < q^h) : 2 < q ∧ 2*p < q ∧ (K+6)*p^2 < q^2 := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hb
  have he := prime_growth hb hpq
  have ht : (K+6)*p < q := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold base; omega)) he
  have hu : 2*p < q := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) ht
  refine ⟨by omega,hu,?_⟩
  have h₁ := Nat.mul_lt_mul_of_pos_right ht hp
  have h₂ := Nat.mul_le_mul_left q (show p ≤ q by omega)
  linarith only [h₁,h₂]

lemma enough_polys {h K p q : ℕ} (hb : (base h K)^h < p)
    (hpq : p^(h+1) < q^h) {D : Finset ℕ} (hD : D.card ≤ 4*K*p) :
    4*q^2 * D.card.choose (degree h) < q^(degree h) := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hb
  have hq : 0 < q := lt_trans (by decide : 0 < 2) (prime_bounds hb hpq).1
  have he := prime_growth hb hpq
  have ha : 4*(4*K)^degree h ≤ (base h K)^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    unfold base
    omega
  have hs : 4*(4*K)^degree h*p^2 < q^2 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ha)
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left he (by decide)
  have ht : 4 * (4*K*p)^degree h < q^(2*h+2) := by
    calc
      _ = (4*(4*K)^degree h*p^2) * (p^(h+1))^2 := by
        rw [mul_pow (4*K), ← pow_mul]
        unfold degree
        ring
      _ < q^2 * (q^h)^2 := Nat.mul_lt_mul_of_lt_of_le hs
        (Nat.pow_le_pow_left hpq.le _) (by positivity)
      _ = _ := by rw [← pow_mul]; ring
  calc
    _ ≤ 4*q^2 * (4*K*p)^degree h := Nat.mul_le_mul_left _
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hD _))
    _ = q^2 * (4 * (4*K*p)^degree h) := by ring
    _ < q^2 * q^(2*h+2) := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = _ := by rw [← pow_add]; unfold degree; ring

end Erdos749.Packets
