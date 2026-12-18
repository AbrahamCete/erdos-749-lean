import Erdos749.Entropy

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

variable {σ β B : ℝ} {d : ℕ}

/-!
For any fixed number of real affine maps, each chosen anew at each
step, the sequence of optimal innovation costs has the same upper
exponential growth rate as the level sizes.
-/

theorem entropy_identity (R : ℕ) (hp : 1 < p)
    (hz : ∀ i, Z i ⊆ range (p^i)) (hc : ∀ i, Cap (Z i) k) :
    entropy (innovation Z R) = entropy (fun n => (Z n).card) := by
  have he (n) : (Z n).card ≤ p^n := (card_le_card (hz n)).trans_eq (card_range _)
  have hu := progress_size hp (fun n => (innovation_size Z R n).trans (he n))
  refine le_antisymm (entropy_mono (innovation_size Z R) (progress_size hp he)) ?_
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have hb₀ : 0 < b := (entropy_nn hu).trans_lt hb
  obtain ⟨B,hB,hu'⟩ := budget_below hb hb₀ hu
  let c := (entropy (fun n => (Z n).card)-b)/2
  have hc' : 0 < c := by unfold c; linarith
  have he' := one_lt_exp_iff.mpr hc'
  have hb₁ := one_lt_exp_iff.mpr hb₀
  obtain ⟨K,hK,hh⟩ := finite_growth R k hp he'
  have hg (n : ℕ) : ((Z n).card:ℝ) ≤ K*B * (exp (b+c))^n := by
    have hh' : 1 ≤ B*(exp b)^n := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hb₁.le)
    refine (hh Z n _ hh' (fun i _ => hz i) (fun i _ => hc i) ?_).trans_eq ?_
    · intro i hi
      apply innovation_cover
      exact (hu' (i+1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb₁.le (by omega)) (by linarith))
    · rw [exp_add,mul_pow]
      ring
  have hl := entropy_le (one_lt_exp_iff.mpr (by linarith : 0 < b+c)).le hg
    (one_le_mul_of_one_le_of_one_le hK hB)
  rw [log_exp] at hl
  unfold c at hl
  linarith

variable {A : Set ℕ}

theorem prefix_entropy (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))) :
    entropy (innovation (levels A p) R) = entropy (fun n => (levels A p n).card) := by
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  exact entropy_identity R hp (fun _ => box_range _ _) (fun _ => cap_boxes hc hC _)

theorem bounded_innovation_subpower (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hm : ∃ J : ℕ, ∀ n : ℕ, innovation (levels A p) R (n+1) ≤ J) (hu : 0 < u) :
    ∃ K : ℕ, ∀ n, (box A n).card^u ≤ K*n := by
  obtain ⟨J,hJ⟩ := hm
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  let α := (p:ℝ)^((u:ℝ)⁻¹)
  have ht : 1 < α := one_lt_rpow hp' (by positivity)
  have he : α^u = p := rpow_inv_natCast_pow (Nat.cast_nonneg _) hu.ne'
  obtain ⟨K,_,hk⟩ := finite_growth R k hp ht
  let B := K*(1+J)
  apply level_interpolation (B := ⌈B^u⌉₊) hp hu
  intro n
  have hh : ((levels A p n).card:ℝ) ≤ B*α^n := hk (levels A p) n (1+J) (by simp)
    (fun _ _ => box_range _ _) (fun _ _ => cap_boxes hc hC _)
    (fun j _ => innovation_cover
      ((Nat.cast_le.mpr (hJ j)).trans (le_add_of_nonneg_left (by norm_num))))
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) hh u
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul,he] at hb
  exact_mod_cast hb.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

end Erdos749.Affine
