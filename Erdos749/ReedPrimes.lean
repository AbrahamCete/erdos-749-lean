import Erdos749.ReedReset
import Mathlib.NumberTheory.Chebyshev

/-! Prime degrees in a broad band provide fresh CRT radices faster
than the growing modulus can exhaust them. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {j s d : ℕ}

lemma prime_supply (hs : 0 < s) (hd : d*s+(s+1) ≤ 2^s) :
    d ≤ Nat.primeCounting (2^s) := by
  open Real in
    have hh : log ((2:ℝ)^s + 1) ≤ (↑s+1) * log 2 := by
      have h₁ : (2:ℝ)^s + 1 ≤ 2^(s+1) := by
        rw [pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=s)]
      have := log_le_log (by positivity) h₁
      rwa [log_pow,Nat.cast_succ] at this
    have hu := Chebyshev.pi_ge (2^s)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hu
    have h₂ : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h₃ : (d:ℝ)*s + (s+1:ℝ) ≤ 2^s := by exact_mod_cast hd
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ hu
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h₃ h₂.le]

lemma prime_band (hj : 2048 ≤ j) :
    2^(505*j+2) ≤ Nat.primeCounting (2^(507*j)) := by
  have hh : 507*j+1 ≤ 2^j := le_trans (by omega) (half_scale (by omega))
  apply prime_supply (by omega)
  have he := mul (le_rfl : 2^(505*j+2) ≤ 2^(505*j+2))
    (le_trans (Nat.le_succ _) hh) le_rfl
  exact add he (relax hh (by omega)) (by omega)

def load (S : Finset ℕ) := ∑ x ∈ S, x

lemma few_used {S : Finset ℕ} (hj : 2048 ≤ j) (hs : load S ≤ 2^(1002*(j+1))) :
    #(S.filter fun x => 2^(505*j) ≤ x) ≤ 2^(505*j) := by
  let T := S.filter fun x => 2^(505*j) ≤ x
  have hh : #T * 2^(505*j) ≤ load S := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum (g:=id) fun _ hx => (mem_filter.mp hx).2) ?_
    exact sum_le_sum_of_subset (filter_subset _ _)
  apply le_of_mul_le_mul_right _ (Nat.two_pow_pos (505*j))
  rw [← pow_add]
  exact (hh.trans hs).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem fresh_prime {S : Finset ℕ} (hj : 2048 ≤ j) (hs : load S ≤ 2^(1002*(j+1))) :
    ∃ h : ℕ, h.Prime ∧ h ∉ S ∧ 2^(505*j) ≤ h ∧ h ≤ 2^(507*j) := by
  by_contra! h
  let T := S.filter fun x => 2^(505*j) ≤ x
  have hh : ((range (2^(507*j)+1)).filter Nat.Prime) ⊆ range (2^(505*j)) ∪ T := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    have hi := mem_range.mp hx
    rcases lt_or_ge x (2^(505*j)) with hl|hl
    · exact mem_union_left _ (mem_range.mpr hl)
    · exact mem_union_right _ (mem_filter.mpr ⟨by
        by_contra hm
        exact (h x hp hm hl).not_ge (Nat.lt_succ_iff.mp hi),hl⟩)
  have hu := (card_le_card hh).trans (card_union_le _ _)
  rw [card_range] at hu
  have hg := prime_band hj
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range,pow_add _ _ 2] at hg
  have hr := hg.trans hu
  have ht : #T ≤ 2^(505*j) := few_used hj hs
  have := Nat.two_pow_pos (505*j)
  omega

end Power

end Erdos749.Reed
