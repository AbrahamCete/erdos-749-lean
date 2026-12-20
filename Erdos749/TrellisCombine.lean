import Erdos749.TrellisCompanion

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
variable {Ω ι : Type} [Fintype Ω] {X : Ω → ℝ} {a b u t : ℝ}

lemma avg_jensen (s : Finset ι) (hs : s.Nonempty) (Y : ι → ℝ) :
    exp ((∑ i ∈ s, Y i) / s.card) ≤ (∑ i ∈ s, exp (Y i)) / s.card := by
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have he := convexOn_exp.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
    (p := Y) (fun _ _ => by positivity) (by simp [hn.ne']) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, ← mul_sum, div_eq_inv_mul] using he

/-- Upper domination by a sum of possibly *dependent* tests. Counting
each test as a row in a product law would be incorrect here. -/
lemma Light.cover (s : Finset ι) (hs : s.Nonempty)
    {c L : ℝ} (hc : 0 < c) (hb : 0 < b) (hL : (s.card : ℝ) ≤ L)
    (Y : ι → Ω → ℝ) (hy : ∀ i ∈ s, Light (Y i) b u)
    (h : ∀ w, 0 ≤ X w ∧ X w ≤ c * ∑ i ∈ s, Y i w) :
    Light X (c*L*b) (c*L*u) := by
  intro t ht
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hp := hn.trans_le hL
  have he (w : Ω) : t*X w/(c*L*b) ≤ (∑ i ∈ s, t*Y i w/b) / s.card := by
    calc
      _ ≤ t*X w/(c*s.card*b) := by
        exact div_le_div_of_nonneg_left (mul_nonneg ht (h w).1) (by positivity)
          (by gcongr)
      _ ≤ t*(c*∑ i ∈ s, Y i w)/(c*s.card*b) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h w).2 ht) (by positivity)
      _ = _ := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
        field_simp
  have hh (w : Ω) := (exp_le_exp.mpr (he w)).trans
    (avg_jensen s hs (fun i => t*Y i w/b))
  refine (avg_le hh).trans ?_
  rw [← Finset.expect_div, avg_sum]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (s := s) (fun i hi => hy i hi t ht)) hn.le).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']
  apply le_of_eq
  congr 1
  field_simp

end Erdos749.Trellis
