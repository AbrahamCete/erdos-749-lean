import Erdos749.BasinGleam

/-! The two budgets propagate differently. The mild price has to
hold for the whole prefix, even when the precision rises. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

variable (h : Route S Z c)


lemma promote (h₁ : 2048 ≤ e) (h₂ : e ≤ n) (h₃ : n ≤ e+1)
    (hx : e*x ≤ d*scale e) : n*x ≤ d*scale n := by
  rcases h₂.eq_or_lt with rfl|hh
  · exact hx
  have hm : 2*scale e ≤ scale n := by
    rw [scale,← pow_succ',scale]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2*e*x := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(e*x) := mul_assoc ..
    _ ≤ 2*(d*scale e) := Nat.mul_le_mul_left _ hx
    _ = d*(2*scale e) := mul_left_comm ..
    _ ≤ _ := Nat.mul_le_mul_left _ hm

def cost (c : ℕ) := 32*chargeFactor c

include h
lemma Route.take (i : ℕ) (hp : epoch (S i)*sumRep (↑(Z i)) t ≤ cost c*scale (epoch (S i))) :
    epoch (S i)*sumRep (↑(Z (i+1))) t ≤ cost c*scale (epoch (S i)) := by
  by_cases ht : first (S i) ≤ t
  · have h₀ : epoch (S i) ≤ 32*mild (epoch (S i)) := by
      have := (h.live i).start
      unfold mild; omega
    refine (Nat.mul_le_mul_right _ h₀).trans ?_
    rw [mul_assoc,cost,mul_assoc]
    exact Nat.mul_le_mul_left _ ((h.stages _).join _ ht)
  have h₁ : sumRep (↑(Z (i+1))) t ≤ sumRep (↑(Z i)) t := by
    apply prefix_le
    intro x hx h'
    by_contra hn
    exact ht (((h.stages i).delay x h' hn).trans hx)
  exact (Nat.mul_le_mul_left _ h₁).trans hp

lemma Route.current (i : ℕ) (t : ℕ) :
    epoch (S i)*sumRep (↑(Z (i+1))) t ≤ cost c*scale (epoch (S i)) := by
  induction i with
  | zero =>
    apply h.take
    rw [h.zero,offload (w:=0) (by simp) (by omega),mul_zero]
    exact Nat.zero_le _
  | succ i ih =>
    apply h.take
    exact promote (h.live i).start (epoch_mono (h.ordered.monotone (Nat.le_succ i)))
      (by rw [h.next i]; exact advances_one (h.live _)) ih

set_option exponentiation.threshold 2048 in
lemma Route.ceiling (i : ℕ) (ht : t < first (S (i+1))) :
    Nat.log 2 (Nat.log 2 t) ≤ 1003*epoch (S i) := by
  rcases Nat.eq_zero_or_pos t with rfl|hp
  · simp
  have hh : Nat.log 2 t ≤ 2^1033 * scale (epoch (S i)) := by
    refine (Nat.log_lt_of_lt_pow hp.ne' ht).le.trans ((Nat.sub_le ..).trans ?_)
    rw [h.next]
    have hu := ((earlier _).trans (short (h.live i))).trans
      (Nat.mul_le_mul_left 2 (h.live i).hi.le)
    rw [← mul_assoc,← pow_succ'] at hu
    exact hu
  have h₁ := Nat.log_mono_right (b:=2) hh
  rw [scale,← pow_add,Nat.log_pow (by decide : 1 < (2:ℕ))] at h₁
  have := (h.live i).start
  omega

lemma Route.global : ∀ᶠ N in atTop, ∀ t ≤ N,
    sumRep (stream Z) t * Nat.log 2 (Nat.log 2 N) ≤ (1003*cost c)*Nat.log 2 N := by
  filter_upwards [eventually_ge_atTop (first (S 0))] with N hN
  obtain ⟨i,hl,hu⟩ := h.sectionAt hN
  intro t ht
  have hh := Nat.mul_le_mul (h.rep (i+1) (ht.trans_lt hu)) (h.ceiling _ hu)
  apply hh.trans
  rw [mul_comm,mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left _ ((h.current i t).trans
    (Nat.mul_le_mul_left _ ((h.live _).measure hl)))

end Erdos749.Basin
