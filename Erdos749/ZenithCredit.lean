import Erdos749.ZenithOperator

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma covered (a : Coin) (R S X Y) :
    |matrix a R S X Y| ≤ pay a R S ordinary X Y +
      (pay a R S double X Y + pay a R S double Y X) := by
  by_cases h : double X Y
  · have hh : pay a R S double X Y = |matrix a R S X Y| := ite_eq_left h
    linarith only [hh,pay_nn a R S ordinary X Y,pay_nn a R S double Y X]
  by_cases g : double Y X
  · have hh : pay a R S double Y X = |matrix a R S Y X| := ite_eq_left g
    rw [symmetric a R S Y X] at hh
    linarith only [hh,pay_nn a R S ordinary X Y,pay_nn a R S double X Y]
  have hh : pay a R S ordinary X Y = |matrix a R S X Y| :=
    ite_eq_left (show ordinary X Y from ⟨h,g⟩)
  linarith only [hh,pay_nn a R S double X Y,pay_nn a R S double Y X]

lemma covered_hot (a : Coin) (R S X Y) :
    hot a R S X Y ≤ pay a R S rare X Y +
      (pay a R S double X Y + pay a R S double Y X) := by
  unfold hot
  split
  next h =>
    have hh : pay a R S rare X Y = pay a R S ordinary X Y := by simp [pay,rare,h]
    rw [hh]
    exact covered a R S X Y
  exact add_nonneg (pay_nn _ _ _ _ _ _) (add_nonneg (pay_nn _ _ _ _ _ _) (pay_nn _ _ _ _ _ _))

/-- The factor 2 on K absorbs the three operator estimates; Ω only occurs
multiplied by the square of the maximum vertex price. -/
theorem Capacity.credit (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (ht : 0 < τ) (hs : τ ≤ 1) (hρ : ρ ≤ τ^2) (hm : σ^2*Ω ≤ τ^2) :
    Credit a N R (2*K) τ := by
  have hk := h.kp
  constructor
  · intro S C G hS hc hg b c
    have hh : Price a N (fun X Y => |matrix a R S X Y|) ((2*K)^7) := by
      apply ((h.norm hr hS).add ((h.high hr hS ht hm).add (h.low hr hS ht hm))).mono (covered a R S)
      linarith only [pow_pos hk 7,mul_le_of_le_one_left (pow_nonneg hk.le 7) hs]
    rw [gram_eq]
    apply le_trans _ ((hh C G hc hg b c τ ht.le).trans (le_of_eq (by ring)))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun X _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
    rw [abs_mul]
  intro S hS b
  have hh : Price a N (hot a R S) (τ*(2*K)^7) := by
    apply ((h.spark hr hS ht hρ).add ((h.high hr hS ht hm).add
      (h.low hr hS ht hm))).mono (covered_hot a R S)
    linarith only [show 0 ≤ τ*K^7 by positivity]
  linarith only [hh _ _ (subset_refl _) (subset_refl _) b b 1 zero_le_one]

end Erdos749.Moment.Zenith
