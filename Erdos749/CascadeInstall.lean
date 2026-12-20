import Erdos749.CascadeNumbers

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Instantiate the three clocks on every finite horizon. -/

variable (n : ℕ)

def ambient := (Nat.exists_prime_lt_and_le_two_mul (2*2^n) (by positivity)).choose
def radixFor := 2^(n+4)

lemma ambient_bounds : (ambient n).Prime ∧ 2*2^n < ambient n ∧ 4*ambient n ≤ radixFor n := by
  obtain ⟨hp,hl,hr⟩ :=
    (Nat.exists_prime_lt_and_le_two_mul (2*2^n) (by positivity)).choose_spec
  refine ⟨hp,hl,?_⟩
  rw [radixFor,pow_add,ambient]
  norm_num
  omega

instance ambient_fact : Fact (ambient n).Prime := ⟨(ambient_bounds n).1⟩

abbrev prime := ambient (width n)
abbrev radix := radixFor (width n)

lemma chosen : (prime n).Prime ∧ 2*2^(width n) < prime n ∧ 4*prime n ≤ radix n :=
  ambient_bounds (width n)

def start :=
  (inner n).start+(middle n).start+(outer n).start+n+4+deadline (prime n) (width n)

lemma fact_start : (inner n).start ≤ start n ∧ (middle n).start ≤ start n ∧
    (outer n).start ≤ start n ∧ n+4 ≤ start n ∧ deadline (prime n) (width n) ≤ start n := by
  unfold start; omega

lemma spacers (d : Level) (h : d.H ≤ width n) : 2*d.A < prime n := by
  refine lt_of_le_of_lt ?_ (chosen n).2.1
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  unfold Level.H at h
  omega

theorem install (N : ℕ) :
    ∃ (R : Row (prime n)) (X : Book),
      Stock (frame n (start n) N) R X (first n).R (width n) 9 48 8 := by
  let s := frame n (start n) N
  obtain ⟨ho,hm,hi,hu,hv⟩ := bounds n
  obtain ⟨h₁,h₂,h₃,hg,hd⟩ := fact_start n
  have hp : 2^width n ≤ prime n := by have := (chosen n).2.1; omega
  have hL : 1 ≤ start n := by omega
  have hh : ∀ k l, Mixed s k l → (inner n).Active k l → (inner n).BottomRate (width n) k l :=
    fun _ _ hkl => bottom_rates n (hL.trans hkl.1) hkl.2.1
  obtain ⟨R,ha,hb,hc⟩ := first_stage (s := s) (first n) (second n) (inner n)
    hp le_rfl hu hv hi h₁ (by change 1 ≤ n+4; omega) hd hh
  have hre : 3 ≤ (second n).r := le_trans (by decide : 3 ≤ 5) hi
  obtain ⟨Y,hy⟩ := (second n).step hc (spacers n _ hu) h₂ hg (by decide) hre hm
    (fun _ _ _ _ => second_balance n) (fun _ _ => second_pay n hL) hb
  have hr : 6 ≤ (first n).r := by
    change 6 ≤ (second n).R
    rw [second_eq]
    ring_nf
    omega
  obtain ⟨Z,hz⟩ := (first n).step hy (spacers n _ le_rfl) h₃ hg (by decide) hr ho
    (fun _ _ _ => first_balance n) (fun _ _ => first_pay n hL) ha
  exact ⟨R,Z,hz⟩

end Erdos749.Cascade
