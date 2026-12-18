import Erdos749.Assembly

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets

variable {h K : ℕ}

/-!
Quantified recurrence of near-full prefixes with an ordered cap linear
in the desired inverse power gap and the inverse error tolerance.
-/

lemma absorb_constant {x y : ℕ} (hm : 16^((h+1)*h) ≤ x)
    (hy : y^(h+1) ≤ 16^(h+1) * x^(h+1+1)) : y^h ≤ x^(h+1) := by
  by_contra! hle
  have ht := Nat.pow_lt_pow_left hle (Nat.succ_ne_zero h)
  have he : (y^h)^(h+1) ≤ (x^(h+1))^(h+1) := by
    calc
      _ = (y^(h+1))^h := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (16^(h+1) * x^(h+1+1))^h := Nat.pow_le_pow_left hy _
      _ = 16^((h+1)*h) * x^((h+1+1)*h) := by rw [mul_pow, pow_mul, pow_mul x]
      _ ≤ x * x^((h+1+1)*h) := Nat.mul_le_mul_right _ hm
      _ = _ := by rw [← pow_mul, show (h+1)*(h+1) = (h+1+1)*h+1 by ring, pow_succ, mul_comm]
  exact ht.not_ge he

/-- For every h, one can bound the *next* good endpoint by the
(1+1/h)-power of the current one. This is not a bound on all prefixes. -/
theorem recurrent_peaks (hh : 0 < h) (K : ℕ) :
    ∃ (A : Set ℕ) (M : ℕ → ℕ), StrictMono M ∧
      (∀ j, M (j+1)^h ≤ M j^(h+1)) ∧
      (∀ j, 1-(23:ℝ)/(K+6) ≤ (A+A).partialDensity Set.univ (M j)) ∧
      (∀ n, sumRep A n ≤ (64*K+20)*(2*h+6)) ∧ (A+A).lowerDensity = 0 := by
  obtain ⟨A,M,hm,hp,hd,hc,hz⟩ := power_gap (h := h+1) (by omega) K
  let T := 16^((h+1)*h)
  refine ⟨A, fun j => M (T+j), fun _ _ he => hm (Nat.add_lt_add_left he T),
    ?_, fun _ => hd _, ?_, hz⟩
  · intro j
    change M ((T+j)+1)^h ≤ M (T+j)^(h+1)
    exact absorb_constant (le_trans (Nat.le_add_right T j) (hm.id_le _)) (hp _)
  · intro n
    exact (hc n).trans_eq (by ring)

theorem power_gap_witness (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
    ∃ (A : Set ℕ) (M : ℕ → ℕ), StrictMono M ∧
      (∀ j, M (j+1)^h ≤ M j^(h+1)) ∧
      (∀ j, 1-ε ≤ (A+A).partialDensity Set.univ (M j)) ∧
      (∀ n, sumRep A n ≤ (64*⌈23/ε⌉₊+20)*(2*h+6)) ∧
      1-ε ≤ (A+A).upperDensity ∧ (A+A).lowerDensity = 0 := by
  let K := ⌈23/ε⌉₊
  obtain ⟨A,M,hm,hp,hd,hc,hz⟩ := recurrent_peaks hh K
  have hK : 23 / ((K:ℝ)+6) ≤ ε := by
    have hh := (div_le_iff₀ he).mp (show 23/ε ≤ (K:ℝ) from Nat.le_ceil _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht : ∀ j, 1-ε ≤ (A+A).partialDensity Set.univ (M j) :=
    fun j => le_trans (sub_le_sub_left hK 1) (hd j)
  exact ⟨A,M,hm,hp,ht,hc,upper_along hm ht,hz⟩

end Erdos749.Packets
