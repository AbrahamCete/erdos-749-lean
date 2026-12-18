import Erdos749.FootprintBudget

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

open Erdos749.Width
variable {A : Set ℕ} {C : ℝ} {m i j n : ℕ}

/-!
Use every possible modulus above a threshold, not just a single tower
of moduli. The infimum is taken in the natural numbers and attained.
-/

def envelope (A : Set ℕ) (T : ℕ) :=
  sInf {b : ℕ | ∃ q ≥ T, 0 < q ∧ (classes A q).card = b}

lemma attain (A : Set ℕ) (T : ℕ) :
    ∃ q ≥ T, 0 < q ∧ (classes A q).card = envelope A T :=
  Nat.sInf_mem (s := {b : ℕ | ∃ q ≥ T, 0 < q ∧ (classes A q).card = b})
    ⟨_,T+1,by omega,by omega,rfl⟩

lemma envelope_le (A : Set ℕ) (ht : T ≤ q) (hq : 0 < q) :
    envelope A T ≤ (classes A q).card := Nat.sInf_le ⟨q,ht,hq,rfl⟩

lemma envelope_mono (A : Set ℕ) : Monotone (envelope A) := by
  intro i j h
  obtain ⟨q,hq,hp,he⟩ := attain A j
  exact (envelope_le A (h.trans hq) hp).trans_eq he

lemma envelope_pos (ha : A.Nonempty) (T : ℕ) : 0 < envelope A T := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨q,_,hp,he⟩ := attain A T
  rw [← he]
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),a,ha,rfl⟩⟩

def toll (A : Set ℕ) (i : ℕ) : ℝ := (4:ℝ)^i/(envelope A (4^i):ℝ)^2

lemma toll_nn (A : Set ℕ) (i : ℕ) : 0 ≤ toll A i := by unfold toll; positivity

theorem prefix_budget (hc : GlobalCap A C) (m : ℕ) :
    (∑ i ∈ range (m+1), toll A i) * (preCount A (4^m))^2 ≤ 6*C*(4:ℝ)^m := by
  choose Q hQ hp he using fun i => attain A (4^i)
  let F := box A (4^m)
  have hh := footprint_budget (B := fun i => envelope A (4^i)) (P := fun _ => F)
    (box_range _ _) (fun _ _ => Subset.refl _) (fun i _ => hQ i)
    (fun i _ => (class_limit A (hp i) (4^m)).trans_eq (he i))
  have hu := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (addEnergy_le (hc.box _)) (by norm_num)) (by positivity))
  change _ * (F.card:ℝ)^2 ≤ _
  by_cases hf : F.card = 0
  · rw [hf]
    have := hc.nn
    simp; positivity
  apply le_of_mul_le_mul_right _ (show 0 < (F.card:ℝ)^2 by positivity)
  rw [mul_assoc,Finset.sum_mul]
  refine LE.le.trans ?_ (hu.trans_eq ?_)
  · exact sum_le_sum fun i _ => le_of_eq (by unfold toll; ring)
  · ring

end Erdos749.Projection
