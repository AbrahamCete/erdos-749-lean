import Erdos749.ShoalGain

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {N₀ : Ω → Finset Ω}

/-- The two shores of a bipartite graph have the same size, and
every vertex on either shore has the same number of neighbours. -/
structure Balanced (N₀ : Ω → Finset Ω) (d : ℕ) : Prop where
  rows : ∀ x, (N₀ x).card = d
  cols : ∀ y, (univ.filter fun x => y ∈ N₀ x).card = d

lemma weak_drop {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    exp (-x) ≤ 1 - x/2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp x)
    (by linarith : 0 ≤ 1 - x/2)
  nlinarith only [he,mul_nonneg hx (sub_nonneg.mpr hu)]

omit [Nonempty Ω] in
lemma exposed (G : Balanced N₀ d) (V : Finset Ω) :
    ∑ x, ((N₀ x \ V).card:ℝ) =
      (d:ℝ) * (Fintype.card Ω - (V.card:ℝ)) := by
  have he (x : Ω) : N₀ x \ V = (univ \ V).filter fun y => y ∈ N₀ x := by
    ext y
    simp [and_comm]
  simp_rw [he,← sum_boole]
  rw [Finset.sum_comm]
  simp_rw [sum_boole, G.cols]
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.cast_sub (card_le_univ V),mul_comm]

/-- A row of fresh independent choices reduces the exponential potential.
Taking expectations of the covered size alone would give a weaker tail. -/
lemma contract (G : Balanced N₀ d) (hm : 2*m*d ≤ Fintype.card Ω)
    (V : Finset Ω) (hv : V.card ≤ m*d) :
    ∑ x, exp (-((m:ℝ)/Fintype.card Ω) * (V ∪ N₀ x).card) ≤
      exp (-((m:ℝ)/Fintype.card Ω) * V.card) *
        (Fintype.card Ω * exp (-((m:ℝ)/Fintype.card Ω)*d/4)) := by
  let c : ℝ := Fintype.card Ω
  let z : ℝ := (m:ℝ)/c
  have hc : 0 < c := by unfold c;positivity
  have hz : 0 ≤ z := by unfold z;positivity
  have hmd : m*d ≤ Fintype.card Ω := by rw [mul_assoc] at hm;omega
  have hh : z * d ≤ (1:ℝ) := by
    rw [show z = m/c by rfl,div_mul_eq_mul_div,div_le_iff₀ hc,one_mul]
    unfold c
    exact_mod_cast hmd
  have hv' : (V.card:ℝ)*2 ≤ c := by
    unfold c
    exact_mod_cast (show V.card*2 ≤ Fintype.card Ω by rw [mul_assoc] at hm;omega)
  calc
    _ ≤ exp (-z*V.card) * (∑ x, (1-z*((N₀ x \ V).card:ℝ)/2)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        have hh' : (N₀ x \ V).card ≤ d := (card_le_card sdiff_subset).trans (G.rows x).le
        have hle := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hh') hz).trans hh
        have he : (V ∪ N₀ x).card = V.card + (N₀ x \ V).card := by
          have h := card_union_add_card_inter V (N₀ x)
          rw [card_sdiff]
          have := card_le_card (inter_subset_right (s₁:=V) (s₂:=N₀ x))
          omega
        rw [he,Nat.cast_add,mul_add,exp_add]
        exact mul_le_mul_of_nonneg_left (by rw [neg_mul];exact weak_drop (by positivity) hle)
          (exp_pos _).le
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,← sum_div,← mul_sum,
          exposed G]
        change c - z * (d * (c - (V.card:ℝ)))/2 ≤ c * exp (-z*d/4)
        apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hc.le)
        nlinarith only [mul_nonneg (mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) d))
          (sub_nonneg.mpr hv')]

end Erdos749.Estuary
