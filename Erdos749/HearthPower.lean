import Erdos749.HearthBudget

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
variable {V₀ : ℕ → Finset ℕ} {α c : ℝ}

def Growth (S : Set ℕ) (α : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ((box S N).card : ℝ) ≤ c*(N : ℝ)^α

theorem Growth.small (h : Growth S α) (ha : 0 ≤ α) (hd : α*(2*d+1) < d)
    (b : ℕ) : Small S d b := by
  obtain ⟨c,hc,h⟩ := h
  let k := 2*d+1
  let D := 512*b*(4^d*2)
  have he : α*(k : ℝ) < d := by simpa [k] using hd
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^((d : ℝ)-α*k)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually (eventually_ge_atTop (((D:ℝ)*(c+1))^k)),
    eventually_ge_atTop 1] with n hn hr h₁
  have hp : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have hp' : (0:ℝ) < n := zero_lt_one.trans_le hp
  have he' : ((box S n).card : ℝ)+1 ≤ (c+1)*(n:ℝ)^α := by
    nlinarith [Real.one_le_rpow hp ha]
  have hw : (((D:ℝ)*(box S n).card + D)^k ≤ (n:ℝ)^d) := by
    calc
      _ ≤ ((D:ℝ)*((c+1)*(n:ℝ)^α))^k := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) D)]
      _ = ((D:ℝ)*(c+1))^k*(n:ℝ)^(α*k) := by
        rw [← mul_assoc,mul_pow,Real.rpow_mul_natCast hp'.le]
      _ ≤ (n:ℝ)^((d : ℝ)-α*k)*(n:ℝ)^(α*k) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by rw [← Real.rpow_add hp', sub_add_cancel, Real.rpow_natCast]
  change (D*((box S n).card + 1))^k ≤ n^d
  rw [mul_add,mul_one]
  exact_mod_cast hw

theorem lists (h : Growth S α) (ha : 0 ≤ α) (hd : α*(2*d+1) < d)
    (hb : 1 ≤ b) (hl : Lists S V₀ b) :
    (∃ A : Set ℕ, (∀ u, sumRep A u ≤ 2*d) ∧
      ∀ᶠ t in atTop, t ∈ S → Holds A V₀ t) ∧
    (∃ A : Set ℕ, S ⊆ A+A ∧ (∀ᶠ u in atTop, sumRep A u ≤ 2*d) ∧
      ∀ᶠ t in atTop, t ∈ S → Holds A V₀ t) := by
  have hd' : 1 ≤ d := Nat.succ_le_of_lt (by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst d; simp at hd; linarith)
  have hr := (h.small ha hd b).ample hb hl
  exact ⟨plant_tail hd' hr,plant_all hd' hr⟩

theorem fit (ha : α < 1/2) : ∃ d : ℕ, α*(2*d+1) < d := by
  obtain ⟨d,hd⟩ := exists_nat_gt (α/(1-2*α))
  exact ⟨d,by linarith [(div_lt_iff₀ (show 0 < 1-2*α by linarith)).mp hd]⟩

end Erdos749.Hearth
