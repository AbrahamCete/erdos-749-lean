import Erdos749.TrapWeight

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
The reserved dyadic bands have indices 8,64,512,.... They give
room for infinitely many translates at only a constant-factor cost
in the logarithmic companion bound.
-/

def special (j : ℕ) := ∃ i : ℕ, j = 8^(i+1)

def reserved (x : ℕ) := special (Nat.log 2 x)

def tax (j : ℕ) := if special j then j else 0

def paid (s : ℕ) := ∑ j ∈ range s, tax j

def allowance (s : ℕ) := 1+s+2*paid s

lemma special.eight (h : special j) : 8 ≤ j := by
  obtain ⟨i,rfl⟩ := h
  exact Nat.le_self_pow (by omega) _

lemma special.gap (h : special j) (hs : special s) (hj : j < s) : 8*j ≤ s := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨n,rfl⟩ := hs
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  by_contra! h
  exact hj.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

lemma special.prev (hs : special s) : paid s = paid (s/8+1) := by
  have := hs.eight
  symm
  apply sum_subset (range_mono (by omega))
  intro j hj hj'
  unfold tax
  have : ¬special j := by
    intro h
    have := h.gap hs (mem_range.mp hj)
    exact hj' (mem_range.mpr (by omega))
  simp [this]

lemma paid_bound (s : ℕ) : paid s ≤ 2*s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero => simp [paid]
    | succ s =>
      rw [show paid (s+1) = paid s + tax s from sum_range_succ _ _]
      by_cases h : special s
      · have := h.eight
        rw [h.prev,tax,ite_eq_left h]
        have := ih (s/8+1) (by omega)
        omega
      · rw [tax,ite_eq_right h]
        have := ih s (by omega)
        omega

lemma special.discount (h : special j) : allowance j ≤ 1+2*j := by
  unfold allowance
  rw [h.prev]
  have := h.eight
  have := paid_bound (j/8+1)
  omega

lemma allowance_bound (s : ℕ) : allowance s ≤ 1+5*s := by
  unfold allowance
  have := paid_bound s
  omega

lemma special_budget : Budget special allowance := by
  constructor
  · intro s t h
    have hu : paid s ≤ paid t :=
      sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _
    unfold allowance
    omega
  · intro s
    have hh (j : ℕ) : weight special allowance j ≤ 1+2*tax j := by
      unfold weight tax
      split
      · exact special.discount (by assumption)
      · simp
    have hu := sum_le_sum (s := range s) fun i _ => hh i
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,mul_one,← Finset.mul_sum] at hu
    change 1 + _ ≤ 1+s + 2*(∑ j ∈ range s, tax j)
    omega

lemma log_band (hl : 2^j ≤ n) (hu : n < 2^(j+1)) : Nat.log 2 n = j := by
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have := Nat.log_lt_of_lt_pow ((show 0 < 2^j by positivity).trans_le hl).ne' hu
  omega

lemma open_bands (s : ℕ) : free reserved 1 special s := by
  intro j _ h n hl hu
  rw [mul_one] at hl hu
  rwa [reserved,log_band hl hu]

lemma reserved_room : room reserved := by
  intro M
  let j := 8^(M+1)
  have hs : special j := ⟨M,rfl⟩
  have hh : M+1 < j :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have hw : M ≤ 2^(j-1) := le_trans (by omega : M ≤ j-1) Nat.lt_two_pow_self.le
  refine ⟨2^(j-1),hw,?_⟩
  intro y hl hu
  have he : 2^j = 2*2^(j-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have he' : 2^(j+1) = 4*2^(j-1) := by rw [pow_succ,he]; ring
  have ht := log_band (j := j) (n := y) (by omega) (by omega)
  rwa [reserved,ht]

end Erdos749.Trap
