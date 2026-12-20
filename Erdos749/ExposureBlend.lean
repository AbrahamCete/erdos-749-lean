import Erdos749.ExposureOuter

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Decompose each independent pair into an active uniform pair of
bias p and a residual no-hit slot. No total variation approximation:
the three nontrivial moments agree exactly. -/

variable {u v : ℕ → ℝ} {p : ℝ} {S A B : Bits}

structure Blend (u v : ℕ → ℝ) (p : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1/2
  left : ∀ i, 0 ≤ u i ∧ u i ≤ p/2
  right : ∀ i, 0 ≤ v i ∧ v i ≤ p/2

namespace Blend

variable (b : Blend u v p)

def portion (u v : ℕ → ℝ) (p : ℝ) (i : ℕ) := u i * v i / p^2

lemma range (i : ℕ) (h : Blend u v p) :
    0 ≤ portion u v p i ∧ portion u v p i ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := h.left i
  obtain ⟨hr,hv⟩ := h.right i
  have hp := h.pos
  unfold portion
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [mul_le_mul hu hv hr (by positivity)]

def toss (b : Blend u v p) : Coin :=
  ⟨portion u v p,fun i => (b.range i).1,fun i => (b.range i).2.trans (by norm_num)⟩

def residue (p q w : ℝ) := (w-q*p)/(1-q)
def leftOnly (i) := residue p (b.toss.p i) (u i)
def rightOnly (i) := residue p (b.toss.p i) (v i)

lemma identities (i : ℕ) :
    b.toss.p i * (p*p) = u i*v i ∧
    b.toss.p i * p + (1-b.toss.p i)*b.leftOnly i = u i ∧
    b.toss.p i * p + (1-b.toss.p i)*b.rightOnly i = v i := by
  have hp := b.pos
  have hm : b.toss.p i ≤ 1/4 := (b.range i).2
  have he : 1-b.toss.p i ≠ 0 := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [← sq]; exact div_mul_cancel₀ _ (by positivity)
  · rw [leftOnly,residue,mul_div_cancel₀ _ he]
    ring
  · rw [rightOnly,residue,mul_div_cancel₀ _ he]
    ring

lemma slot (i : ℕ) : Slot (b.leftOnly i) (b.rightOnly i) := by
  obtain ⟨hl,hu⟩ := b.left i
  obtain ⟨hr,hv⟩ := b.right i
  have hp := b.pos
  have hh := b.small
  obtain ⟨he,h₁,h₂⟩ := b.identities i
  have hm : b.toss.p i ≤ 1/4 := (b.range i).2
  have hx : 0 < 1-b.toss.p i := by linarith
  have hq := mul_nonneg (b.toss.pos i) hp.le
  constructor
  · apply nonneg_of_mul_nonneg_right _ hx
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [he,mul_le_mul_of_nonneg_left (hv.trans (by linarith : p/2 ≤ p)) hl,
      congrArg (· * p) h₁]
  · apply nonneg_of_mul_nonneg_right _ hx
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [he,mul_le_mul_of_nonneg_right (hu.trans (by linarith : p/2 ≤ p)) hr,
      congrArg (· * p) h₂]
  · apply le_of_mul_le_mul_left _ hx
    linarith only [h₁,h₂,hu,hv,hm,hh,hq]

lemma mixture (i : ℕ) (A B : Bits) :
    b.toss.p i * both A B i p p +
      (1-b.toss.p i) * single A B i (b.leftOnly i) (b.rightOnly i) =
      both A B i (u i) (v i) := by
  obtain ⟨he,h₁,h₂⟩ := b.identities i
  unfold both single
  split_ifs <;> linarith only [he,h₁,h₂]

end Blend

end Erdos749.Moment.Exposure
