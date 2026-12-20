import Erdos749.ShieldFourth

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! The same profile pays for the fourth moment matrix, the
on-diagonal reserve and every coverage slack. -/

variable {a : Coin} {δ η : ℝ}

def slack (a : Coin) (δ : ℝ) (n : ℕ) :=
  if 2-128*δ ≤ a.total n then 165*δ else 1

structure Profile (a : Coin) (δ : ℝ) : Prop extends Localize.Fits a δ where
  gram : ∀ L, Priced a (range L)
  mid : ∀ i, a.p i ≠ 0 → a.total (2*i) ≤ 1/2
  cost : ∀ᶠ N in atTop, ∑ n ∈ range N, slack a δ n ≤ 166*δ*N

lemma Profile.bounds (h : Profile a δ) (n) :
    0 ≤ slack a δ n ∧ slack a δ n ≤ 1 := by
  have := h.pos
  have := h.small
  unfold slack
  split <;> constructor <;> linarith

lemma slack_small (h : Localize.Fits a δ)
    (ht : ∀ᶠ N in atTop, ∑ n ∈ range N, Prism.slope a (2-64*δ) 0 n < (128*δ^2)*N) :
    ∀ᶠ N in atTop, ∑ n ∈ range N, slack a δ n ≤ 166*δ*N := by
  have h₀ := h.pos
  have he (n) : 128*δ*slack a δ n ≤ 128*δ*(165*δ) + Prism.slope a (2-64*δ) 0 n := by
    unfold slack Prism.slope
    split <;> nlinarith [h.total n]
  filter_upwards [ht] with N hn
  have hh := sum_le_sum (s := range N) (fun i _ => he i)
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 128*δ by positivity)
  linarith only [hn,hh]

theorem supply (hδ : 0 < δ) (hd : δ ≤ 1/512) : ∃ a : Coin, Profile a δ := by
  let u := 2-64*δ
  have hu : 0 < u := by unfold u; linarith
  have ht : u ≤ 2 := by unfold u; linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (2*u/(δ^2)^2)
  obtain ⟨s,hk,hL⟩ := thick (by positivity : 0 < 1/(2*u)) (by positivity : 0 < δ^2)
    (by positivity : 0 < δ/4) K
  let r := √(2*u/s.U)
  have hU : 0 < (s.U:ℝ) := by exact_mod_cast s.Upos
  have hr : 0 ≤ r := sqrt_nonneg _
  have hb : r ≤ δ^2 := by
    refine (sqrt_le_iff).mpr ⟨sq_nonneg _,?_⟩
    rw [div_le_iff₀ hU,mul_comm ((δ^2)^2)]
    exact (div_le_iff₀ (by positivity : 0 < (δ^2)^2)).mp (hK.le.trans (by exact_mod_cast hk))
  let a := rayCoin s.L s.S (show r ∈ Set.Icc (0:ℝ) 1 from ⟨hr,hb.trans (by nlinarith)⟩)
  have H : Pattern u r s a := by
    refine ⟨hu,Real.sq_sqrt (by positivity),fun _ => rfl,?_⟩
    field_simp
    norm_num
  have hf : Localize.Fits a δ := ⟨hδ,hd,fun i => (H.bounded hr i).trans hb,H.shield.1⟩
  refine ⟨a,hf,priced hf (fourth H hr ht hL),H.shield.2,slack_small hf (H.cheap hr ?_)⟩
  nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg δ),sq_pos_of_pos hδ]

theorem for_budget (hη : 0 < η) :
    ∃ (δ : ℝ) (a : Coin), Profile a δ ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, slack a δ n < η*N := by
  let δ := min (1/512) (η/200)
  obtain ⟨a,h⟩ := supply (δ := δ) (by unfold δ; positivity) (min_le_left _ _)
  refine ⟨δ,a,h,?_⟩
  filter_upwards [h.cost,eventually_gt_atTop 0] with N hn hN
  exact hn.trans_lt (mul_lt_mul_of_pos_right (by
    linarith only [hη,show δ ≤ η/200 from min_le_right _ _]) (by positivity))

end Erdos749.Moment.Shield
