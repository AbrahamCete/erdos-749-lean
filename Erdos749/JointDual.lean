import Erdos749.JointRisk

open Finset Real AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Joint

/-! The dual of the bounded change-of-measure problem. A sign-dependent
choice of one endpoint of the allowed interval works for any one score. -/

variable {n d s N r : ℕ} {f : Finset ℕ → ℝ} {T : Finset ℕ}

def lo (d s r : ℕ) (T F : Finset ℕ) :=
  if valid d s r T F then (1:ℝ)-1/2^r else 0
def hi (d s r : ℕ) (T F : Finset ℕ) :=
  if valid d s r T F then (1:ℝ)+1/2^r else 0

def tilt (d s r : ℕ) (T : Finset ℕ) (f : Finset ℕ → ℝ) (F : Finset ℕ) :=
  if 0 ≤ f F then lo d s r T F else hi d s r T F

lemma lo_nonneg (d s r T F) : 0 ≤ lo d s r T F := by
  unfold lo
  split
  · exact sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  · exact le_rfl

lemma tilt_mem (d s r T f) :
    tilt d s r T f ∈ Set.Icc (lo d s r T) (hi d s r T) := by
  have hh (F) : lo d s r T F ≤ hi d s r T F := by
    unfold lo hi
    split
    · linarith only [show (0:ℝ) ≤ 1/2^r by positivity]
    · exact le_rfl
  constructor <;> intro F <;> unfold tilt <;> split <;> first | exact hh _ | exact le_rfl

lemma tilt_point (d s r T f F) :
    2^r * (tilt d s r T f F * f F) + |f F| ≤
      2^r * f F + (2^r+1) * loss d s r T f F := by
  by_cases hv : valid d s r T F
  · rcases le_or_gt 0 (f F) with hf|hf
    · rw [loss,ite_eq_left hv,tilt,ite_eq_left hf,lo,ite_eq_left hv,abs_of_nonneg hf]
      exact le_of_eq (by field_simp; ring)
    · rw [loss,ite_eq_left hv,tilt,ite_eq_right (not_le_of_gt hf),hi,ite_eq_left hv,abs_of_neg hf]
      exact le_of_eq (by field_simp; ring)
  · have hh : tilt d s r T f F = 0 := by simp [tilt,lo,hi,hv]
    rw [hh,loss,ite_eq_right hv]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (f F))
      (show 0 ≤ (2:ℝ)^r by positivity)]

lemma dual (r : ℕ) (ht : T ⊆ range N) (hs : T.card ≤ 2^s)
    (h : ∀ n ∈ T, Cube n d f) :
    (draw d s r).E (range N) (fun F => tilt d s r T f F * f F) ≤ (draw d s r).E (range N) f := by
  have he := (draw d s r).mono (range N) (tilt_point d s r T f)
  rw [Coin.add,Coin.add,Coin.scale,Coin.scale,Coin.scale] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^r)
  linarith only [he,union_bound r ht hs h]

end Erdos749.Moment.Joint
