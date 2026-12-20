import Erdos749.MosaicWeight

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! The limiting probability of no *additional* hits, normalized
by the moment of the prescribed hits. It is uniformly positive at
all allowed states, including the state's parity (the diagonal). -/

variable {a : Coin} {δ σ μ : ℝ} {c n j R : ℕ} {X T : V}

def alt (f : ℕ → ℝ) := f 0 - f 1 + f 2/2 - f 3/6 + f 4/24

def ratio (c : ℕ) (μ : ℝ) := alt (fun j => rate c j * μ^j)

lemma alt_const (x : ℝ) (f : ℕ → ℝ) : alt (fun i => x*f i) = x*alt f := by
  unfold alt; ring

lemma alt_bound {f g : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j ≤ 4, |f j - g j| ≤ b) : |alt f - alt g| ≤ 4*b := by
  have h0 := abs_le.mp (h 0 (by decide))
  have h1 := abs_le.mp (h 1 (by decide))
  have h2 := abs_le.mp (h 2 (by decide))
  have h3 := abs_le.mp (h 3 (by decide))
  have h4 := abs_le.mp (h 4 (by decide))
  unfold alt
  rw [abs_le]
  constructor <;> linarith

lemma total_nonneg (a : Coin) (n) : 0 ≤ a.total n := sum_nonneg fun _ _ => a.prob_pos _ _

lemma term_bound (hj : j ≤ 4) (hμ : 0 ≤ μ) (hu : μ ≤ 2) : μ^j ≤ 16 := by
  exact (pow_le_pow_left₀ hμ hu j).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    hj).trans (by norm_num))

lemma ratio_bound (c) (hμ : 0 ≤ μ) (hu : μ ≤ 2) : |ratio c μ| ≤ 64 := by
  have he (j) (hj : j ≤ 4) : |rate c j * μ^j - 0| ≤ 16 := by
    rw [sub_zero,abs_of_nonneg (mul_nonneg (rate_le _ _).1 (pow_nonneg hμ j))]
    exact (mul_le_of_le_one_left (pow_nonneg hμ j) (rate_le _ _).2).trans (term_bound hj hμ hu)
  have := alt_bound (g := fun _ => 0) (f := fun j => rate c j * μ^j) (by norm_num) he
  norm_num [show alt (fun _ => 0) = 0 by norm_num [alt]] at this
  exact this

lemma ratio_lower (hc : c ≤ 8) (hs : 0 < δ) (hd : δ ≤ 1/512) (_hμ : 0 ≤ μ)
    (hu : μ ≤ 2-64*δ) (ho : c%2 = 1 → μ ≤ 1/2) :
    δ^2 ≤ ratio c μ := by
  have h₁ : δ^2 ≤ δ := by nlinarith
  have h₂ : δ^2 ≤ 1/3 := by linarith
  have ht : 0 < 2-μ := by linarith
  interval_cases c
  · have hh : ratio 0 μ = (2-μ)/3 + (2-μ)^4/48 := by
      norm_num [ratio,alt,rate,shade];ring
    rw [hh];linarith [sq_nonneg ((2-μ)^2)]
  · have := ho rfl
    norm_num [ratio,alt,rate,shade]
    nlinarith [mul_nonneg (sq_nonneg μ) (by linarith : 0 ≤ 3-μ)]
  · have hh : ratio 2 μ = 1/3 + (2-μ)^3/12 := by
      norm_num [ratio,alt,rate,shade];ring
    rw [hh];linarith [pow_pos ht 3]
  · have := ho rfl
    norm_num [ratio,alt,rate,shade]
    nlinarith
  · have hh : ratio 4 μ = (2-μ)^2/4 := by norm_num [ratio,alt,rate,shade];ring
    rw [hh]
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 64*δ) (by linarith : 64*δ ≤ 2-μ) 2,
      sq_nonneg δ]
  · have := ho rfl
    norm_num [ratio,alt,rate,shade];linarith
  · norm_num [ratio,alt,rate,shade,abs_of_pos hs];linarith
  · norm_num [ratio,alt,rate,shade,abs_of_pos hs];linarith
  · norm_num [ratio,alt,rate,shade,abs_of_pos hs];linarith



end Erdos749.Moment.Mosaic
