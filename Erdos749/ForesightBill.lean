import Erdos749.ForesightBase

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Foresight
open Trellis Harbor

open scoped BigOperators
variable {α : ℕ → Type} {i j m n : ℕ} {b : ℝ} {Ω : Type} [Fintype Ω]
variable {C : Cost α} {F G : State α} {R : Rule α}

lemma headroom (i : ℕ) : 2*(i:ℝ)+1 ≤ 64^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith

lemma dormant (h : Delayed C) (hi : i^2 ≤ n) :
    (∑ u, bill C b F i n u) ≤ 1 := by
  simp only [bill,outside h hi,Nat.cast_zero,mul_zero,zero_div,zero_sub,sum_const,
    card_univ,nsmul_eq_mul,Fintype.card_prod,word_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow]
  nlinarith [log_four.2]

lemma bill_total (h : Delayed C) (he : energy C b F i ≤ 64^i) :
    (∑ n ∈ range ((i+1)^2), ∑ u, bill C b F i n u) ≤ 2*64^i := by
  rw [show (i+1)^2 = i^2+(2*i+1) by ring, sum_range_add, two_mul ((64:ℝ)^i)]
  apply add_le_add he
  refine le_trans (sum_le_sum (fun j _ => dormant h (Nat.le_add_right (i^2) j))) ?_
  simpa using headroom i

lemma expected (h : Delayed C) (he : energy C b F i ≤ 64^i)
    {X : Ω → α i} (hx : LightStep C b i X) :
    (𝔼 w, step C b F i (X w)) ≤ 6*64^i := by
  refine le_trans (b := 3 * ∑ n ∈ range ((i+1)^2), ∑ u, bill C b F i n u) ?_
    (by linarith [bill_total h he])
  unfold step
  rw [avg_sum (f := fun w n => ∑ u, bill C b F i n u *
    exp (√(n:ℝ) * (C i n (X w) u) / b)), mul_sum]
  apply sum_le_sum
  intro n _
  rw [avg_sum (f := fun w u => bill C b F i n u * exp (√(n:ℝ) * (C i n (X w) u) / b)),
    mul_sum]
  apply sum_le_sum
  intro u _
  rw [← mul_expect,mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (hx n u) (exp_pos _).le

lemma afford (h : Delayed C) (he : energy C b F i ≤ 64^i) {P : α i → Prop}
    (ho : Obtainable C b i P) :
    ∃ x, P x ∧ step C b F i x ≤ 64^(i+1) := by
  obtain ⟨Ω,fi,ne,X,hx,hl⟩ := ho
  have hs : Safe (fun w => step C b F i (X w) ≤ 64^(i+1)) (1/8) := by
    refine le_trans (prob_markov (f := fun w => step C b F i (X w))
      (fun _ => step_nonneg ..) (by positivity : 0 < (64:ℝ)^(i+1))
      (fun _ hn => le_of_not_ge hn)) ?_
    rw [div_le_iff₀ (by positivity), pow_succ]
    linarith [expected h he hl, (by positivity : 0 < (64:ℝ)^i)]
  obtain ⟨w,hw⟩ := (hx.both hs).choose (by norm_num)
  exact ⟨X w,hw⟩

end Erdos749.Foresight
