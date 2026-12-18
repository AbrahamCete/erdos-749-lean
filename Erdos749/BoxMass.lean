import Erdos749.Halving

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
If every digit has small atoms and the product distribution hits G
often, then G has many representations at one target. The two orientations
of a nonconstant top digit pair double the multiplicity in the induction.
-/

theorem low_multiplicity (h : F.Nonempty) (hq : 0 < q) (hg : G ⊆ range (q^t))
    (hc : ∀ n, ways G G n < 2^t) {v : ℝ} (hv : 0 ≤ v)
    (ha : ∀ i < t, ∀ a ∈ range q, law F q i a ≤ v^(2^(t-1):ℕ)) :
    mass F q t G ≤ 2*v := by
  induction t generalizing G v with
  | zero =>
    have he : G = ∅ := by
      by_contra! hne
      obtain ⟨x,hx⟩ := hne
      have hb : 0 < ways G G (x+x) :=
        card_pos.mpr ⟨(x,x),mem_solutions.mpr ⟨⟨hx,hx⟩,rfl⟩⟩
      have := hc (x+x)
      simp only [pow_zero] at this
      omega
    simp [he,mass,hv]
  | succ t ih =>
    by_cases h₁ : 1 ≤ v
    · exact (mass_le_one h hq hg).trans (by linarith)
    have hat (a) (ha' : a ∈ range q) : law F q t a ≤ v :=
      (ha t (by omega) a ha').trans (pow_le_of_le_one hv (le_of_not_ge h₁) (by positivity))
    have hlo (i) (hi : i < t) (a) (ha' : a ∈ range q) :
        law F q i a ≤ (v^2)^(2^(t-1):ℕ) := by
      rw [← pow_mul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ t)]
      exact ha i (by omega) a ha'
    let R := fun a b => mass F q t (slice G (q^t) a ∩ slice G (q^t) b)
    have ho (a b) (hne : a ≠ b) : R a b ≤ 2*v^2 := by
      apply ih _ _ (sq_nonneg v) hlo
      · intro x hx
        exact mem_range.mpr (in_slice.mp (mem_inter.mp hx).1).1
      · intro n
        have hp := (double_ways (pow_pos hq t) hne G n).trans_lt (hc _)
        rw [pow_succ'] at hp
        omega
    let d := law F q t
    have row (a) (ha' : a ∈ range q) :
        ∑ b ∈ range q, d a * d b * R a b ≤
        d a * (2*v^2) + v * (d a * R a a) := by
      calc
        _ ≤ ∑ b ∈ range q, (d b * (d a * (2*v^2)) +
            if a = b then v * (d a * R a a) else 0) := by
          refine sum_le_sum fun b _ => ?_
          have hda : 0 ≤ d a := law_nn _ _ _ _
          have hdb : 0 ≤ d b := law_nn _ _ _ _
          by_cases he : a = b
          · subst b
            rw [ite_eq_left rfl]
            have hra : 0 ≤ R a a := mass_nn _ _ _ _
            linarith only [mul_le_mul_of_nonneg_right (show d a ≤ v from hat a ha')
              (mul_nonneg hda hra),mul_nonneg (mul_nonneg hda hda)
                (show 0 ≤ 2*v^2 by positivity)]
          · rw [ite_eq_right he,add_zero]
            exact (mul_le_mul_of_nonneg_left (ho a b he) (mul_nonneg hda hdb)).trans_eq (by ring)
        _ = _ := by
          rw [sum_add_distrib,← Finset.sum_mul,sum_ite_eq,ite_eq_left ha',
            show ∑ b ∈ range q, d b = 1 from law_total h hq t,one_mul]
    have hm : mass F q (t+1) G ^2 ≤ 2*v^2 + v * mass F q (t+1) G := by
      refine ((square_mass h hq hg).trans (sum_le_sum row)).trans_eq ?_
      rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
        show ∑ a ∈ range q, d a = 1 from law_total h hq t,one_mul,mass_single _ _ _ _ hq hg]
    nlinarith only [hm,hv,mass_nn F q (t+1) G]

/-- A product of independent digit marginals must rarely hit a set
with fewer than 2^t representations of each sum. -/
theorem mass_ceiling (h : F.Nonempty) (hq : 0 < q) (hg : G ⊆ range (q^t))
    (hc : ∀ n, ways G G n < 2^t) {d : ℝ} (hd : 0 ≤ d)
    (ha : ∀ i < t, ∀ a ∈ range q, law F q i a ≤ d) :
    (mass F q t G / 2) ^ (2^(t-1):ℕ) ≤ d := by
  let k := (2^(t-1):ℕ)
  let v := d^((k:ℝ)⁻¹)
  have he : v^k = d := rpow_inv_natCast_pow hd (by unfold k; positivity)
  have h₁ : mass F q t G ≤ 2*v := low_multiplicity h hq hg hc (rpow_nonneg hd _) <|
    fun i hi a ha' => (ha i hi a ha').trans_eq he.symm
  exact (pow_le_pow_left₀ (div_nonneg (mass_nn _ _ _ _) (by norm_num))
    (show mass F q t G / 2 ≤ v by linarith) k).trans_eq he

end Erdos749.Width.Blocks
