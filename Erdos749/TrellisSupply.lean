import Erdos749.TrellisScale

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
variable {m p : ℕ} {V : Type} {s : Finset V}

def demand (m : ℕ) (s : Finset V) : ℝ :=
  max (1/(2:ℝ)^(m/5000)) (s.card / (2:ℝ)^m)

lemma demand_pos (m : ℕ) (s : Finset V) : 0 < demand m s :=
  lt_of_lt_of_le (by positivity) (le_max_left ..)

lemma rate_demand (hm : 12500 ≤ m) (hp : 2^(m/2500-1) ≤ p)
    (hu : 4^m ≤ 2^10000 * p^5000) (s : Finset V) :
    rate p s ≤ 6 * (2:ℝ)^5000 * demand m s := by
  have hh : 2^(m/5000) ≤ p :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m/5000 ≤ m/2500-1)).trans hp
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hh
  rw [rate_eq hp0, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · have hh' : (2:ℝ)^(m/5000) ≤ p := by exact_mod_cast hh
    refine le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hh') ?_
    exact le_trans (le_max_left ..)
      (le_mul_of_one_le_left (demand_pos m s).le (one_le_pow₀ (by norm_num)))
  · have hu' : (2:ℝ)^m ≤ (2:ℝ)^5000 * (p : ℝ)^2500 := by
      exact_mod_cast width_high hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm ((2:ℝ)^5000), mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)

abbrev Word (m : ℕ) := ZMod (4^m)

/-- Uniform constants in all widths and all admissible histories. -/
structure Stock (Q C : ℕ) (b B : ℝ) : Prop where
  qpos : 0 < Q
  cpos : 0 < C
  bpos : 0 < b
  Bpos : 0 < B
  supply : ∀ m : ℕ, 100000000 ≤ m → ∀ A T : Finset (Finset (Word m)), Sized m A T →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (Word m)) (v : ℕ),
      v ≤ 2^m ∧ 2^m ≤ Q*v ∧ (∀ w, (f w).card = v) ∧ (∀ w w', Bound (f w) (f w') C) ∧
      ∀ s, s ∈ A ∨ s ∈ T → ∀ t,
        Light (fun w => (mixed s (f w) t : ℝ)) b (B*demand m s)

theorem supply : ∃ (Q C : ℕ) (b B : ℝ), Stock Q C b B := by
  let c := (2 : ℕ)^10000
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
  intro m hm A T h
  have hm' : 12500 ≤ m := le_trans (by decide : 12500 ≤ 100000000) hm
  obtain ⟨p,hp,hp',hp'',hn,hu⟩ := radix_prime hm'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨Ω,i,j,f,hf,hb,hl⟩ := words hp' hn hu (h.lists hm hp'')
  refine ⟨Ω,i,j,f,p^2500,width_low hn,width_high hu,hf,hb,?_⟩
  intro s hs t
  apply (hl s hs t).weaken
  · exact mul_pos (mul_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hk)) (Nat.cast_pos.mpr hi)
  · rw [mul_assoc ((c:ℝ)*k)]
    exact mul_le_mul_of_nonneg_left (rate_demand hm' hp'' hu s)
      (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg k))

end Erdos749.Trellis
