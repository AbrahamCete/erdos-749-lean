import Erdos749.TridentSpread

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


variable {A B V Ω : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  {s : Finset V} {D : Finset A} {T : Finset B} {F : V → A} {H : V → B}
  {c d k y : ℝ}

set_option exponentiation.threshold 5500

def fit (p n : ℕ) (c : ℝ) (s : Finset V) (F : V → A) (D : Finset A) :=
  ∀ t, hits s (back F t) D ≤ 2*c*Trellis.quota p s / (p:ℝ)^n

omit [Fintype B] in
lemma first_fit (hp : 1 ≤ p) (hA : Fintype.card A = p^1500) (hc : 1 ≤ c)
    (hD : (D.card:ℝ) ≤ c*(p:ℝ)^750)
    (hs : variance s F ≤ (p:ℝ)^2721) : fit p 750 c s F D := by
  intro t
  rw [back_hits,hits_fibres]
  let R := D.map (Equiv.subLeft t).toEmbedding
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := lt_of_lt_of_le zero_lt_one hp'
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hr : (R.card:ℝ) ≤ c*(p:ℝ)^750 := by rwa [show R = _ from rfl,card_map]
  have h : R.card * variance s F ≤ (c*(p:ℝ)^1749)^2 := by
    refine le_trans (mul_le_mul hr hs (variance_nonneg _ _) (by positivity)) ?_
    rw [mul_pow,mul_assoc,← pow_add,← pow_mul]
    exact mul_le_mul (by nlinarith) (pow_le_pow_right₀ hp' (by decide)) (by positivity)
      (by positivity)
  apply (small_prefix s F R (by positivity) h).trans
  rw [hA,Nat.cast_pow,mul_assoc 2 c,two_mul,add_div]
  apply add_le_add
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hr quota_size (Nat.cast_nonneg _) (by positivity)) (by positivity))
    rw [mul_assoc c,mul_assoc c,mul_assoc c,
      mul_comm ((p:ℝ)^750) (Trellis.quota p s),mul_assoc,← pow_add]
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left quota_low hc0.le

omit [AddCommGroup B] [Fintype A] in
lemma fitting (hp : 0 < p) (hc : 1 ≤ c) (hd : 1 ≤ d) (hB : Fintype.card B = p^(r+r))
    (hT : (T.card:ℝ) ≤ d*(p:ℝ)^r) (hf : fit p n c s F D) (t : A) :
    hits s (back F t) D * (T.card/(Fintype.card B:ℝ)) ≤
      2*(c*d)*Trellis.quota p s / (p:ℝ)^(n+r) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hq := quota_pos hp s
  rw [hB,Nat.cast_pow]
  apply (mul_le_mul (hf t)
    (div_le_div_of_nonneg_right hT (by positivity)) (by positivity) (by positivity)).trans
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp)

lemma tilt (hp : 9 ≤ p) (hc : 1 ≤ c) (hn : m+u+64 ≤ 2499)
    [Fintype Ω] {X : Ω → ℝ} (h : Light X ((p:ℝ)^u)
      (2*c*Trellis.quota p s / (p:ℝ)^m)) :
    Safe (fun w => X w ≤ 2*(3*c)*Trellis.quota p s / (p:ℝ)^m)
      (1 / (p:ℝ)^20002) := by
  have hp1 := le_trans (by decide : 1 ≤ 9) hp
  have hq := quota_pos hp1 s
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp1
  have hp0 : 0 < (p:ℝ) := lt_of_lt_of_le zero_lt_one hp'
  rw [mul_assoc 2 c,mul_div_assoc] at h
  rw [show 2*(3*c)*Trellis.quota p s / (p:ℝ)^m =
    6*(c*Trellis.quota p s/(p:ℝ)^m) by ring]
  apply (large_tilt h (by positivity) (by positivity)).weaken
  refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (small_exp (by exact_mod_cast hp))
  rw [div_div,le_div_iff₀ (by positivity),← pow_add,← pow_add]
  exact (pow_le_pow_right₀ hp' (by omega : 64+(m+u) ≤ 2499)).trans
    (quota_low.trans (le_mul_of_one_le_left hq.le hc))

end Erdos749.Trident
