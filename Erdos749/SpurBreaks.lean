import Erdos749.SpurStair

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

/-- A single set of breakpoints controls every radius and every
test. The point 0 is not a compulsory breakpoint. -/
theorem staircase (hf : F.Nonempty) (hc : height F ≤ C) :
    ∃ S, S.card ≤ Nat.log 2 C ∧ Spaced S 0 ∧ Controls F S 0 := by
  exact descend (hc.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))
    (Subset.refl _) hf (by simp)

def Compressed (F : Finset ℕ) (n u r : ℕ) :=
  2^u * labels F r ≤ 2^n

def Peaks (F : Finset ℕ) (n b : ℕ) := 2^n ≤ 2^b * F.card

lemma reach (hc : Controls F S 0) (hp : Peaks F n b)
    (hu : b+1 ≤ u) (hh : Compressed F n u r) :
    ∃ s ∈ S, s ≤ r ∧ u ≤ b+4*s+2 := by
  have hh' : 2^u * labels F r ≤ 2^b*F.card := hh.trans hp
  have ht : Falls F 0 r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^b by positivity)
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)).trans hh'
  obtain ⟨s,hs,hl,hk⟩ := hc r ht
  have hj := hh'.trans_lt (Nat.mul_lt_mul_of_pos_left hk (show 0 < 2^b by positivity))
  rw [← mul_assoc,← pow_add] at hj
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hj)
  exact ⟨s,hs,hl,by omega⟩

lemma collapse (hc : Controls F S 0) (hp : Peaks F n b)
    (hu : b+d+1 ≤ u) (hh : ¬ Free F n 2 d u) (hl : u ≤ n) :
    ∃ s ∈ S, s ≤ u ∧ u ≤ b+d+4*s+2 := by
  have ht : Compressed F n (u-d) u := by
    have he := le_of_not_gt (mt free_iff.mpr hh)
    exact (Nat.mul_le_mul_left _ he).trans_eq (by rw [← pow_add];congr 1;omega)
  obtain ⟨s,hs,he,hg⟩ := reach hc hp (by omega) ht
  exact ⟨s,hs,he,by omega⟩

def Profile (F : Finset ℕ) (n b : ℕ) (S : Finset ℕ) :=
  ∀ r u, b+1 ≤ u → 2^u * labels F r ≤ 2^n →
    ∃ s ∈ S, s ≤ r ∧ u ≤ b+4*s+2

theorem profile (hf : F.Nonempty) (hc : height F ≤ C) (hp : Peaks F n b) (h : F ⊆ G) :
    ∃ S, S.card ≤ Nat.log 2 C ∧ Spaced S 0 ∧ Profile G n b S := by
  obtain ⟨S,hs,hS,hc'⟩ := staircase hf hc
  refine ⟨S,hs,hS,fun r u hu hr => reach hc' hp hu ?_⟩
  exact (Nat.mul_le_mul_left _ (Scree.labels_mono h r)).trans hr

end Erdos749.Spur
