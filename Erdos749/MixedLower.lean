import Erdos749.MixedNumbers

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Lower half of the minimax theorem. The same small history works for
*every* span multiplier L up to 4u², even with a polynomial allowance
for the response's self counts.
-/

variable {P p s k u L : ℕ}

lemma log_choice (hk : 256 ≤ k) (hu : 0 < u) (hs : 0 < s) (he : p = k^12*u^2*s)
    (hp : (k*u)^(20*k) ≤ p) (hv : p ≤ (k*u)^(64*k)) :
    ∃ D, good (p^2) k s (k^3*u*p) (72*k) (↑((k*u)^(2*k):ℕ)) D := by
  have hk₀ : 0 < k := by omega
  have hp₀ : 0 < p := by rw [he]; positivity
  apply choice (by positivity) hk₀ hs (by positivity) (by positivity) (binary_size hv)
    _ (log_self hk hu hv)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_price hk hu hs he hp) (by norm_num)) (by positivity)).trans
      (by exact_mod_cast log_entropy hk hu hs he)

lemma response_size (hk : 256 ≤ k) (he : p = k^12*u^2*s) (hp : 2*p ≤ P)
    (hl : L ≤ 4*u^2) : L^2*16*(k*s) ≤ (L*P)/k^10 := by
  have hk₀ : 0 < k := by omega
  have hh : 16*L ≤ k*u^2 := by
    have := Nat.mul_le_mul_right (u^2) hk
    omega
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ = 16*L*(L*k^11*s) := by ring
    _ ≤ k*u^2*(L*k^11*s) := Nat.mul_le_mul_right _ hh
    _ = L*p := by rw [he]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem lower (h : calibrated P u k) :
    ∃ D ⊆ range (P^2), k^2*u*D.card ≤ 4*P ∧ (∀ n, ways D D n ≤ 144*k) ∧
      ∀ L > 0, L ≤ 4*u^2 →
        hard D ((L*P)^2) ((L*P)/k^10) ((k*u)^(2*k)) k := by
  obtain ⟨s,p,hs,he,hp,hl,hv⟩ := h.round
  have hk := h.hk
  have hu := h.hu
  have hk₀ : 0 < k := by omega
  have hp₀ : 0 < p := by rw [he]; positivity
  obtain ⟨D,hd⟩ := log_choice hk hu hs he hp ((by omega : p ≤ P).trans h.hi)
  have hc : k^2*u*D.card ≤ 4*P := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < k*p)
    calc
      _ = k^3*u*p*D.card := by ring
      _ ≤ 8*p^2*k := hd.2.1
      _ = k*p*(4*(2*p)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
  refine ⟨D,hd.1.trans (range_mono ?_),hc,?_,?_⟩
  · have := Nat.pow_le_pow_left hv 2
    nlinarith
  · intro n
    exact (hd.2.2.1 n).trans_eq (by ring)
  · intro L hL hL'
    apply (hd.hard (by positivity) (by positivity : 0 < L^2*16) le_rfl).weaken
      Subset.rfl _ (response_size hk he hv hL') le_rfl
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl 2).trans_eq (by ring))

end Erdos749.Mixed
