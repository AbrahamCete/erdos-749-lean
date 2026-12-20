import Erdos749.TrellisKernel

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
variable {q a b : ℝ} {k d r u s : ℕ}

lemma price_div (hq : 1 ≤ q) (ha : a ≤ q^d) (hd : d+s ≤ u) :
    a / q^u ≤ 1 / q^s := by
  have hp : 0 < q := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hq hd

lemma price_moment (hq : 1 ≤ q) (ha : 0 ≤ a) (h : a ≤ q^d)
    (hd : d*k+r+s ≤ r*k) :
    a^k * (q^r / (q^r)^k) ≤ 1 / q^s := by
  rw [← mul_div_assoc, ← pow_mul]
  refine price_div hq (d := d*k+r) ?_ hd
  rw [pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h k) (by positivity)

lemma price_fibre (hq : 2 ≤ q) (ha : 0 ≤ a) (h : a ≤ q^d)
    (hd : d*k+r+k+s ≤ r*k+u*k) :
    (a^k * (q^r / (q^r)^k)) / ((q^u)^k / 2^k) ≤ 1 / q^s := by
  have hp : 0 < q := by linarith
  rw [← mul_div_assoc, div_div_eq_mul_div, div_mul_eq_mul_div,
    div_div, ← pow_mul, ← pow_mul, ← pow_add]
  refine price_div (by linarith : 1 ≤ q) (d := d*k+r+k) ?_ hd
  rw [pow_add, pow_add, pow_mul]
  gcongr

lemma price_family (hq : 1 ≤ q) (ha : a ≤ q^r) :
    a * (1 / q^(r+1)) ≤ 1 / q := by
  rw [← mul_div_assoc, mul_one]
  simpa only [pow_one] using price_div hq ha (show r+1 ≤ r+1 from le_rfl)

variable {Ω ι : Type} [Fintype Ω]

lemma safe_family {p : ℕ} (hp : 1 ≤ p) (S : Finset ι) (hS : S.card ≤ p^r)
    (P : ι → Ω → Prop) (h : ∀ i ∈ S, Safe (P i) (1 / (p : ℝ)^(r+1))) :
    Safe (fun w => ∀ i ∈ S, P i w) (1/(p : ℝ)) := by
  apply (safe_each S P h).weaken
  exact price_family (by exact_mod_cast hp : 1 ≤ (p : ℝ))
    (r := r) (by exact_mod_cast hS)

end Erdos749.Trellis
