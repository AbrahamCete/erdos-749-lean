import Erdos749.ClaspCone

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}

/-- Good strict intensity, with half the intended slack. -/
structure Band (μ β : ℝ) : Prop where
  pos : 0 < β
  le : β ≤ 1
  top : μ ≤ 2
  close : 64*(2-μ) ≤ β^2

lemma Band.low (h : Band μ β) : 1 < μ := by
  nlinarith only [h.close,h.pos,h.le]

lemma Band.major (h : Band μ β) :
    0 < 3*β+β^2 - 2*(2-μ)*(1+β)+(2-μ)^2 := by
  have hh := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr h.top)
  nlinarith only [h.close,hh,h.pos,sq_nonneg (2-μ),sq_nonneg β]

lemma Band.outer (h : Band μ β) :
    0 ≤ 3*β+β^2+2*(2-μ)-2*(2-μ)^2-(2-μ)^2*β/2+(2-μ)^3/2 := by
  have ht := sub_nonneg.mpr h.top
  have hh := mul_le_mul_of_nonneg_left h.le (sq_nonneg (2-μ))
  have hk : (2-μ)^2 ≤ 2-μ := pow_le_of_le_one ht (by linarith [h.low]) (by decide)
  linarith only [h.close,hh,hk,h.pos,ht,pow_nonneg ht 3]

lemma Band.inner (h : Band μ β) : 0 ≤
    6*β^2+2*β^3-(2-μ)*(8+9*β/2+3*β^2+β^3/2) +
      (2-μ)^2*(11+3*β)-(2-μ)^3*(6+β)+(2-μ)^4*(7/4+β/4)-(2-μ)^5/4 := by
  have hp := h.pos
  have hd := sub_nonneg.mpr h.top
  have ht : 2-μ ≤ 1 := by linarith [h.low]
  have h1 : 8+9*β/2+3*β^2+β^3/2 ≤ 16 := by
    linarith only [h.le,pow_le_one₀ hp.le h.le (n:=2),pow_le_one₀ hp.le h.le (n:=3)]
  have h2 := mul_le_mul (pow_le_of_le_one hd ht (by decide : 3 ≠ 0))
    (show 6+β ≤ 7 by linarith only [h.le]) (by positivity) hd
  linarith only [mul_le_mul_of_nonneg_left h1 hd,h2,h.close,hd,
    pow_le_of_le_one hd ht (by decide : 5 ≠ 0),pow_nonneg hp.le 3,
    show 0 ≤ (2-μ)^2*(11+3*β) by positivity,
    show 0 ≤ (2-μ)^4*(7/4+β/4) by positivity]

def factor (μ β : ℝ) (k : ℕ) :=
  match k with
  | 0 => μ-1+β
  | 1 => μ+β
  | 2 => μ+1+β
  | 3 => μ/2+2+β
  | _ => (3+β)/2

def seq (μ β : ℝ) (k : ℕ) := μ^k * factor μ β k

/-- The order-two and order-three determinants, and the determinant
of the one-coordinate residual Gram matrix. -/
def minor (a b c : ℝ) := a*c-b^2
def det (a b c d e f : ℝ) := minor a b d*f-a*e^2+2*b*c*e-d*c^2

lemma Band.pivot (h : Band μ β) :
    0 < minor (seq μ β 0) (seq μ β 1) (seq μ β 1 + seq μ β 2) := by
  have hh := mul_pos (show 0 < μ by linarith [h.low]) h.major
  unfold minor seq
  simp only [factor]
  linarith only [hh]

lemma Band.second (h : Band μ β) :
    0 ≤ minor (seq μ β 1) (seq μ β 2) (seq μ β 2 + seq μ β 3) := by
  have hh := mul_nonneg (pow_nonneg (show 0 ≤ μ by linarith [h.low]) 3) h.outer
  unfold minor seq
  simp only [factor]
  linarith only [hh]

lemma Band.third (h : Band μ β) :
    0 ≤ det (seq μ β 0) (seq μ β 1) (seq μ β 2) (seq μ β 1 + seq μ β 2)
      (2*seq μ β 2 + seq μ β 3) (2*seq μ β 2 + 4*seq μ β 3 + seq μ β 4) := by
  have hh := mul_nonneg (mul_nonneg (pow_nonneg (show 0 ≤ μ by linarith [h.low]) 3)
    (sub_nonneg.mpr h.top)) h.inner
  unfold det minor seq
  simp only [factor]
  linarith only [hh]

end Erdos749.Moment.Vela
