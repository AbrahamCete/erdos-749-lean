import Erdos749.MixedWindow

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Use integers only for scale selection. The old span is P², and the
new one is (LP)², where L is within a factor four of u². A subsequent
logarithm comparison is independent of the combinatorial construction.
-/

variable {P p s k a u L : ℕ}

structure calibrated (P u k : ℕ) : Prop where
  hk : 256 ≤ k
  hu : 0 < u
  lo : 4*(k*u)^(20*k) ≤ P
  hi : P ≤ (k*u)^(64*k)

lemma calibrate (ha : 256 ≤ a) (hu : 0 < u) (hp : 4*(a*u)^(20*a) ≤ P) :
    ∃ k, a ≤ k ∧ calibrated P u k := by
  let f (x : ℕ) := 4*(x*u)^(20*x) ≤ P
  let _ : DecidablePred f := fun _ => inferInstanceAs (Decidable (_ ≤ P))
  have top (x : ℕ) (hx : 0 < x) (h : f x) : x ≤ P := by
    have := (Nat.le_mul_of_pos_right x hu).trans (Nat.le_self_pow
      (show 20*x ≠ 0 by omega) (x*u))
    unfold f at h
    omega
  have ha' := top a (by omega) hp
  let k := Nat.findGreatest f P
  have hak : a ≤ k := Nat.le_findGreatest (P := f) ha' hp
  have hk : 256 ≤ k := by omega
  have hk₀ : 0 < k := by omega
  have hn : P < 4*((k+1)*u)^(20*(k+1)) := by
    by_contra! h
    have hl := Nat.le_findGreatest (P := f) (top (k+1) (by omega) h) h
    exact (Nat.not_succ_le_self k) hl
  refine ⟨k,hak,hk,hu,Nat.findGreatest_spec (P := f) ha' hp,hn.le.trans ?_⟩
  have h₁ : (k+1)*u ≤ (k*u)^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul (by nlinarith) (Nat.le_self_pow (by decide) u)
  have hk' := Nat.le_mul_of_pos_right k hu
  calc
    _ ≤ k*u * ((k*u)^2)^(20*(k+1)) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ _)
    _ = (k*u)^(2*(20*(k+1))+1) := by
      rw [pow_succ (k*u) (2*(20*(k+1))), pow_mul (k*u) 2, mul_comm]
    _ ≤ (k*u)^(64*k) := Nat.pow_le_pow_right (by positivity) (by omega)

lemma calibrated.round (h : calibrated P u k) :
    ∃ s p : ℕ, 0 < s ∧ p = k^12*u^2*s ∧ (k*u)^(20*k) ≤ p ∧ P ≤ 4*p ∧ 2*p ≤ P := by
  obtain ⟨hk,hu,hp,_⟩ := h
  have hk₀ : 0 < k := by omega
  let v := k^12*u^2
  have hv : 0 < v := by dsimp [v]; positivity
  let s := P/(4*v)+1
  let p := v*s
  have h₁ : P < 4*p := by
    rw [show 4*p = 4*v*(P/(4*v)+1) by dsimp [p,s]; ring]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have h₂ : 4*p ≤ P+4*v := by
    dsimp [p,s]
    rw [← mul_assoc, mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₃ : v ≤ (k*u)^(20*k) := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hk₀ (by omega))
      (Nat.pow_le_pow_right hu (by omega))
  exact ⟨s,p,Nat.succ_pos _,rfl,by omega,h₁.le,by omega⟩

lemma binary_size (hp : p ≤ (k*u)^(64*k)) : p^2 ≤ 2^(128*k^2*u) := by
  calc
    _ ≤ ((2^(k*u))^(64*k))^2 := Nat.pow_le_pow_left
      (hp.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _
    _ = _ := by rw [← pow_mul,← pow_mul]; ring_nf

lemma calibrated.big (h : calibrated P u k) : k ≤ P := by
  have hk := h.hk
  have hp := h.lo
  have := (Nat.le_mul_of_pos_right k h.hu).trans
    (Nat.le_self_pow (show 20*k ≠ 0 by omega) (k*u))
  omega

end Erdos749.Mixed
