import Erdos749.SpliceQuery

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n} {P : Packet D k} {S : Bands D} {α : Tags k}
variable {Ω Γ I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}
variable {B : ℝ} {L : ℕ} {W : Finset (Word D.width)}

def Lane.bump (D : Lane n) := D.a / 128

structure Scale (D : Lane n) (k : ℕ) (B : ℝ) : Prop where
  pos : 0 < D.a
  narrow : 5000*D.a ≤ D.width
  wide : D.width ≤ 2^25*D.a
  ample : D.width ≤ 2^D.bump
  many : 0 < k
  few : k ≤ 2^D.bump
  cost : 8*B ≤ (2:ℝ)^D.bump

structure Fee (b₀ B : ℝ) (L : ℕ) : Prop where
  pos : 0 < L
  small : 4*(1+80*b₀)*2^25 ≤ L
  large : 24*B+80*b₀ ≤ L

lemma fee (b₀ B : ℝ) : ∃ L, Fee b₀ B L := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (max (4*(1+80*b₀)*2^25) (24*B+80*b₀)))
  obtain ⟨hl,hh⟩ := max_lt_iff.mp hL
  exact ⟨L,by exact_mod_cast (show (0:ℝ) < L by linarith),
    (max_lt_iff.mp hh).1.le,(max_lt_iff.mp hh).2.le⟩

lemma cap_demand {j : ℕ} {s : Finset (Word m)} (h : s.card ≤ 2^(m+j)) :
    demand m s ≤ 2^j := by
  apply max_le
  · exact (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans
      (one_le_pow₀ (by norm_num))
  · rw [div_le_iff₀ (by positivity), mul_comm, ← pow_add]
    exact_mod_cast h

lemma sparse_demand {j : ℕ} {s : Finset (Word m)} (hj : 5000*j ≤ m)
    (h : s.card ≤ 2^(m-j)) : demand m s ≤ 1/(2:ℝ)^j := by
  apply max_le
  · apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hw := Nat.mul_le_mul_right (2^j) h
    rw [← pow_add,Nat.sub_add_cancel (by omega)] at hw
    exact_mod_cast hw

lemma exp_low (a j : ℕ) (h : 4*j ≤ a) : exp (a/4)*(2:ℝ)^j ≤ 2^a := by
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow]
  have hw : 4*(j:ℝ) ≤ a := by exact_mod_cast h
  nlinarith [log_two_gt_d9, log_two_lt_d9]

lemma Scale.width_pos (h : Scale D k B) : 1 ≤ (D.width:ℝ) := by
  have hh := h.narrow
  have hp := h.pos
  exact_mod_cast (by omega : 1 ≤ D.width)

lemma Scale.low (h : Scale D k B) (hB : 0 < B) (hw : W.card ≤ 2^(D.width-D.a)) :
    exp (D.a/4) * (2*k*(4*(B*demand D.width W))) ≤ 1 := by
  have hs := sparse_demand h.narrow hw
  have hf : (k:ℝ) ≤ 2^D.bump := by exact_mod_cast h.few
  have ht := mul_le_mul hf h.cost (by positivity) (by positivity)
  have he := exp_low D.a (D.bump+D.bump) (by unfold Lane.bump; omega)
  rw [pow_add] at he
  have hu := mul_le_mul_of_nonneg_left ht (exp_pos (D.a/4)).le
  have hh := mul_le_mul hu hs (demand_pos _ _).le (by positivity)
  have hv := (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 1/(2:ℝ)^D.a)).trans_eq (mul_one_div_cancel (by positivity))
  linarith

end Erdos749.Splice
