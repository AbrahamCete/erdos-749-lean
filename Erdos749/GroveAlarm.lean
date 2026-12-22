import Erdos749.GroveExcess

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! A density gap at every cut of a normalized rate would have to
appear as an entire mass of surplus pairs at an intermediate scale. -/

variable {A : Set ℕ}

lemma overrun (hk : 0 < k) (hm : M < 2*k*(e*(box A M).card))
    (hl : (box A M).card ≤ e + (2*M*C).sqrt) :
    M < 32*k^2*(C+1)*e^2 := by
  let d := (2*M*C).sqrt
  have hd : d^2 ≤ 2*M*C := Nat.sqrt_le' _
  have h : M < 2*k*(e*(e+d)) := hm.trans_le
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
  rcases le_total d e with h₁ | h₁
  · have hs : M < 4*k*e^2 := by
      nlinarith only [h,Nat.mul_le_mul_left (2*k*e) h₁]
    apply hs.trans_le
    apply Nat.mul_le_mul_right
    have := Nat.mul_le_mul_left (4*k) hk
    nlinarith [Nat.le_mul_of_pos_right (32*k^2) (Nat.succ_pos C)]
  have hs : M < 4*k*e*d := by
    nlinarith only [h,Nat.mul_le_mul_left (2*k*e) h₁]
  have hp : 0 < M := by
    by_contra! h'
    have hm : M = 0 := by omega
    rw [hm] at hd hs
    have : d = 0 := by nlinarith
    simp [this] at hs
  have hd' := Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)
  rw [mul_pow] at hd'
  apply Nat.lt_of_mul_lt_mul_left (a:=M)
  exact lt_of_lt_of_le (by simpa only [sq] using hd' : M*M < (4*k*e)^2*d^2) (calc
    (4*k*e)^2*d^2 ≤ (4*k*e)^2*(2*M*C) := Nat.mul_le_mul_left _ hd
    _ ≤ M*(32*k^2*(C+1)*e^2) := by nlinarith [Nat.zero_le (M*k^2*e^2)])

theorem alert (hk : 0 < k) (h : C+2*T < cost k N)
    (hd : ∀ M, T ≤ M → M ≤ N → 2*k*(box (A+A)ᶜ M).card ≤ M) :
    ∃ M, T ≤ M ∧ M ≤ N ∧ M < 32*k^2*(C+1)*excess A C (2*M)^2 := by
  obtain ⟨M,hl,hr,he⟩ := spill h hd
  exact ⟨M,hl,hr,overrun hk he (loss A C M)⟩

def late (k N : ℕ) := pace k N ^ 2 / 4

lemma late_large (hr : Rate (pace k)) (C : ℕ) :
    ∀ᶠ N in atTop, C * (pace k N + 1) + 2 * late k N < cost k (N/2) := by
  filter_upwards [pace_large hr (2*C)] with N hh
  rw [mul_assoc 2 C] at hh
  have := pace_sq k N
  unfold late
  omega

lemma late_grows (hr : Rate (pace k)) : Tendsto (late k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hr.grows.eventually (eventually_ge_atTop (4*b))] with N hN
  change 4*b ≤ pace k N at hN
  unfold late
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  nlinarith

theorem raid (hk : 2 ≤ k) (hr : Rate (pace k))
    (hd : 1-1/((2*k:ℕ):ℝ) < (A+A).lowerDensity) (D : ℕ) :
    ∀ᶠ N in atTop, ∀ B : Set ℕ, peak B N ≤ D*(pace k N+1) →
    ∃ M, late k N ≤ M ∧ 2*M ≤ N ∧ M < 2*k*debit A B M := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (density_margin hd)
  filter_upwards [late_large hr D,(late_grows hr).eventually (eventually_ge_atTop T)]
    with N hh hl
  intro B hB
  obtain ⟨M,hm,hM,hx⟩ := edit hh (A:=A) (B:=B)
    (fun m h _ => (FiniteTest.holes_iff (by omega : 0 < 2*k) A m).mpr (ht _ (le_trans hl h)))
    (fun t h => peak_le.mp hB t (by omega))
  exact ⟨M,hm,by omega,hx⟩

theorem alarm (hk : 2 ≤ k) (hr : Rate (pace k))
    (hd : 1-1/((2*k:ℕ):ℝ) < (A+A).lowerDensity) (D : ℕ) :
    ∀ᶠ N in atTop, ∀ C ≤ D*(pace k N+1),
    ∃ M, late k N ≤ M ∧ 2*M ≤ N ∧ M < 32*k^2*(C+1)*excess A C (2*M)^2 := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (density_margin hd)
  filter_upwards [late_large hr D,(late_grows hr).eventually (eventually_ge_atTop T)]
    with N hh hl
  intro C hc
  obtain ⟨M,hm,hM,hx⟩ := alert (by omega : 0 < k)
    (lt_of_le_of_lt (Nat.add_le_add_right hc _) hh) (A:=A)
    (fun m h _ => (FiniteTest.holes_iff (by omega : 0 < 2*k) A m).mpr (ht _ (le_trans hl h)))
  exact ⟨M,hm,by omega,hx⟩

end Erdos749.Grove
