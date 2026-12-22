import Erdos749.ReefBay

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {e : Register t n} {ht : 0 < t} {I : Finset (Fin n)} {L : Layout n}

lemma wheel_fine (e : Register t n) (ht : 0 < t) (h : 2*k*t.totient < t) :
    Fine (wheel ht e) k := by
  constructor
  intro i m hm
  obtain ⟨hd,_⟩ := Nat.mem_divisors.mp (e i).property
  have he := Nat.le_of_dvd (Nat.totient_pos.mpr ht) (Nat.totient_dvd_of_dvd hd)
  have hu := panel_bounds (Nat.pos_of_dvd_of_pos hd ht) hm
  refine ⟨hu.1, lt_of_le_of_lt (pow_le_pow_left₀ (by linarith : 0 ≤
    (panel (e i).val).eval ((3:ℤ)^m)) hu.2 k) ?_⟩
  rw [← pow_mul, pow_mul (3:ℤ) m]
  apply pow_lt_pow_right₀ (one_lt_pow₀ (by norm_num) hm.ne')
  have := (Nat.mul_le_mul_left (2*k) he).trans_lt h
  nlinarith

lemma small_reefs (hg : Fine (wheel ht e) (k*k)) (hm : 0 < m) (hk : 0 < k) :
    (circumference ((wheel ht e).radix m) (reef e k))^k ≤ period m t := by
  let ρ := (wheel ht e).radix m
  have hc (i : Fin n) : (ρ i)^(k*k) ≤ period m t := by
    have hh := (hg.bounds i m hm).2
    rw [← (wheel ht e).radix_cast hg hm] at hh
    have hl : (ρ i)^(k*k) < 3^(m*(2*t)) := by exact_mod_cast hh
    unfold period;omega
  by_contra! h
  apply (not_le_of_gt (Nat.pow_lt_pow_left h hk.ne'))
  rw [circumference,← pow_mul,← prod_pow]
  apply le_trans (prod_le_prod (s := reef e k) fun i _ => hc i)
  rw [prod_const]
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (period_gt hm ht)) (reef_size e ht k)

lemma OrdinaryList.of_bill (hg : Fine (wheel ht e) B) (hm : 0 < m)
    (h : Bill (Small e k) L) : OrdinaryList (m*(2*t)) ((wheel ht e).radix m) L := by
  intro I hi
  obtain ⟨j,hj,hd,_,rfl⟩ := h I hi
  rw [island_span hg hm hj hd]
  exact ordinary_period hm hj hd

lemma period_ge {j : ℕ} (hj : 0 < j) : period m 1 ≤ period m j := by
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj))) _

end Erdos749.Reef
