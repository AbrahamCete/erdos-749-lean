import Erdos749.CoupledRepairRows

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

variable (P : Plan) {k l N : ℕ}

lemma aux_pay (hk : P.start ≤ k) (h : P.u.Active k l) :
    P.u.P k * P.u.P l * (6*P.u.width k l) * 2^(3*k) ≤ P.auxKeep k * P.s.modulus^(k-l) := by
  apply le_of_mul_le_mul_right _ (pow_pos P.u.D_pos l)
  have he : P.u.width k l*P.u.D^l ≤ 2*P.u.P k*P.u.P l := Nat.div_mul_le_self _ _
  calc
    _ ≤ 2^4 * (P.u.P k*P.u.P l)^2 * 2^(3*k) := by
      have hh := Nat.mul_le_mul_left (6*P.u.P k*P.u.P l*2^(3*k)) he
      linarith only [hh,Nat.zero_le ((P.u.P k*P.u.P l)^2 * 2^(3*k))]
    _ ≤ P.auxKeep k * (2^P.W)^(k-l)*P.u.D^l := by
      rw [auxKeep,P.u.D_power,Scheme.P,Scheme.P,← pow_add (2:ℕ) (P.u.e*k),← pow_mul,
        ← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have hh := P.repair_scale hk h
      rw [mul_add] at hh
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right k P.u.rate_pos
      have := P.start_ge
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left P.field _))

lemma repair_budget (hk : P.start ≤ k) (hl : l < k) (hN : k ≤ N) (h : P.u.Active k l) :
    (∑ w : P.s.Draw N, (P.repairs (P.s.extend w) k l).card) * 2^(3*k) ≤
      Fintype.card (P.s.Draw N)*P.auxKeep k := by
  apply le_of_mul_le_mul_right _ (pow_pos P.s.p_pos (k-l))
  rw [mul_right_comm]
  apply le_trans (Nat.mul_le_mul_right _ (P.repair_total hN hl h))
  rw [mul_right_comm,mul_comm _ (Fintype.card _),mul_assoc (Fintype.card _)]
  exact Nat.mul_le_mul_left _ (P.aux_pay hk h)

lemma damage_draw (hk : P.start ≤ k) (hN : k ≤ N) :
    (∑ w : P.s.Draw N, (P.damaged (P.s.extend w) k).card) *
      2^(2*k) ≤ Fintype.card (P.s.Draw N)*P.auxKeep k := by
  let L := (range k).filter (P.u.Active k)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^k)
  rw [mul_assoc,← pow_add,show 2*k+k = 3*k by omega]
  have he (w : P.s.Draw N) : (P.damaged (P.s.extend w) k).card ≤
      ∑ l ∈ L, (P.repairs (P.s.extend w) k l).card := card_biUnion_le
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun w _ => he w)))
  rw [sum_comm,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun l hl =>
    P.repair_budget hk (mem_range.mp (mem_filter.mp hl).1) hN (mem_filter.mp hl).2))
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by rw [card_range]; exact
    Nat.lt_two_pow_self.le))

lemma damage_budget (hk : P.start ≤ k) (hN : k ≤ N) :
    (∑ a : P.Options N, (P.damaged (P.s.extend a.1) k).card) *
      2^(2*k) ≤ Fintype.card (P.Options N)*P.auxKeep k := by
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [sum_const,card_univ,smul_eq_mul]
  rw [← Finset.mul_sum,mul_assoc,mul_comm _ (Fintype.card (P.Schedule N)),mul_assoc]
  exact Nat.mul_le_mul_left _ (P.damage_draw hk hN)

lemma clean_many {w : P.s.Table} (hk : P.start ≤ k)
    (h : (P.damaged w k).card < P.auxKeep k) : P.auxKeep k ≤ (P.clean w k).card := by
  unfold clean
  have := P.many_bins hk
  have := card_le_card_sdiff_add_card (s := P.bins k) (t := P.damaged w k)
  omega

end Erdos749.Coupled.Plan
