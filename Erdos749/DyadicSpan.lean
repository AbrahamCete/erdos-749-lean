import Erdos749.DyadicGap

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

/-!
Normalize the least exponent to zero. At most three further doublings
in the gap estimate are needed. The zero-column case is excluded
separately: powers of two alone are additively Sidon.
-/

variable {e a : Four} {K : ℕ}

theorem bounded_span (hp : ∀ i, 0 < a i) (hu : ∀ i, a i ≤ 2^K) (h : clash (scaled e a))
    (hz : ∃ i, e i = 0) (j : Fin 4) : e j ≤ 3*(K+2) := by
  by_contra! hhi
  obtain ⟨i,hi⟩ := hz
  have he (r : ℕ) (hr : r ≤ 4) : r+1 ≤ (low e (r*(K+2))).card := by
    induction r with
    | zero => exact card_pos.mpr ⟨i,low_mem.mpr (by omega)⟩
    | succ r ih =>
      have hr' : r ≤ 3 := by omega
      have hs : r*(K+2) < e j := (Nat.mul_le_mul_right _ hr').trans_lt hhi
      have hn : (low e (r*(K+2))).Nonempty := ⟨i,low_mem.mpr (by omega)⟩
      have hu' : low e (r*(K+2)) ≠ univ := fun h =>
        hs.not_ge (low_mem.mp (by rw [h]; exact mem_univ j))
      obtain ⟨k,hk,hk'⟩ := no_gap hp hu h hn hu'
      rw [Nat.succ_mul]
      refine lt_of_le_of_lt (ih (by omega)) (card_lt_card ⟨?_,?_⟩)
      · exact fun _ hx => low_mem.mpr ((low_mem.mp hx).trans (Nat.le_add_right _ _))
      · exact fun h => hk.not_ge (low_mem.mp (h (low_mem.mpr hk'.le)))
  have hh := (he 4 le_rfl).trans (card_le_univ _)
  simp at hh

lemma max_power {a b c d : ℕ} (h : 2^a+2^b = 2^c+2^d) :
    max a b ≤ max c d := by
  by_contra! he
  have hh : 2^c+2^d ≤ 2^max a b := by
    refine (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left c d))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right c d))).trans ?_
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) he
  rcases le_total a b with hl|hl
  · rw [max_eq_right hl] at hh
    have : 0 < 2^a := by positivity
    omega
  · rw [max_eq_left hl] at hh
    have : 0 < 2^b := by positivity
    omega

lemma no_pure (e : Four) : ¬clash (scaled e (fun _ => 1)) := by
  unfold clash scaled
  simp only [mul_one]
  rintro ⟨he,h₁,h₂⟩
  have hh := congrArg (fun n : ℕ => 2^n) (le_antisymm (max_power he) (max_power he.symm))
  rcases le_total (e 0) (e 1) with h|h <;> rcases le_total (e 2) (e 3) with k|k <;>
    simp only [max_eq_left,max_eq_right,h,k] at hh <;> omega

end Erdos749.Dyadic
