import Erdos749.LagoonScreen

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Trellis
set_option exponentiation.threshold 11000
/-- Uniform constants in all widths and all admissible histories. -/
structure Arsenal (Q C : ℕ) (b B : ℝ) : Prop where
  qpos : 0 < Q
  cpos : 0 < C
  bpos : 0 < b
  Bpos : 0 < B
  supply : ∀ m N : ℕ, ∀ [NeZero N], 100000000 ≤ m → 4^m ≤ N → N ≤ 4^(m+1) → ∀ A T : Finset (Finset (ZMod N)), Sized m A T →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (ZMod N)) (v : ℕ),
      v ≤ 2^m ∧ 2^m ≤ Q*v ∧ (∀ w, (f w).card = v) ∧ (∀ w w', Bound (f w) (f w') C) ∧
      ∀ s, s ∈ A ∨ s ∈ T → ∀ t,
        Light (fun w => (mixed s (f w) t : ℝ)) b (B*demand m s)

theorem supply : ∃ (Q C : ℕ) (b B : ℝ), Arsenal Q C b B := by
  let c := 4 * (2 : ℕ)^10000
  let k := (2 : ℕ)*2^5000
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 < k := by unfold k; positivity
  have hl := limit_pos 750
  have hj := limit_pos 625
  have hi := limit_pos 1125
  refine ⟨2^5000, c*k*(limit 750 * limit 625 * limit 1125),
    (c:ℝ)*k*limit 1125, (c:ℝ)*k*(6*2^5000), ?_⟩
  refine ⟨pow_pos (by decide) _,
    Nat.mul_pos (Nat.mul_pos hc hk) (Nat.mul_pos (Nat.mul_pos hl hj) hi),
    mul_pos (mul_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hk)) (Nat.cast_pos.mpr hi),
    mul_pos (mul_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hk)) (by positivity), ?_⟩
  intro m N inst hm hn' hu' A T h
  have hm' : 12500 ≤ m := le_trans (by decide : 12500 ≤ 100000000) hm
  obtain ⟨p,hp,hp',hp'',hn,hu⟩ := radix_prime hm'
  let : Fact p.Prime := ⟨hp⟩
  have hN : N ≤ c*p^5000 := by
    rw [pow_succ,mul_comm] at hu'
    unfold c
    rw [mul_assoc]
    exact hu'.trans (Nat.mul_le_mul_left _ hu)
  obtain ⟨Ω,i,j,f,hf,hb,hl⟩ := words hp' (hn.trans hn') hN (h.lists hm hp'')
  refine ⟨Ω,i,j,f,p^2500,width_low hn,width_high hu,hf,hb,?_⟩
  intro s hs t
  apply (hl s hs t).weaken
  · exact mul_pos (mul_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hk)) (Nat.cast_pos.mpr hi)
  · rw [mul_assoc ((c:ℝ)*k)]
    exact mul_le_mul_of_nonneg_left (rate_demand hm' hp'' hu s)
      (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg k))

end Erdos749.Lagoon
