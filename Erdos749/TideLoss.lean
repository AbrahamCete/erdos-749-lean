import Erdos749.TideShore

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! The two errors not charged to the frequency belt can be made
small without knowing either its width parameter or the horizon. -/

variable {B η : ℝ}

def loss (B c η : ℝ) (j : ℕ) :=
  1/(j : ℝ) + (4*η + (2/(j : ℝ))^2 * B) / c^2

lemma budget (Y : Set ℕ) (hc : 0 < c) (hj : 0 < j) (hn : 0 < N)
    (hL : 0 < L) (hm : L ≤ M) (hu : 4*M*j ≤ N)
    (wide : ∀ n < N, 4*M ≤ n → c * M ≤ (load A M n : ℝ))
    (hf : (N : ℝ) * swing A N M L ≤ (4*η + (2/(j : ℝ))^2 * B) * N^2) :
    ((dark (raise Y L) N).card : ℝ) ≤ loss B c η j * N + 2 * breach A Y N / c := by
  have hx : (4 : ℝ)*M ≤ 1/(j : ℝ) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast hu
  have hv : swing A N M L ≤ (4*η + (2/(j : ℝ))^2 * B) * N := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℝ))
    exact hf.trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
  apply (shore_transfer Y hL hm wide hc.le).trans
  rw [add_mul]
  apply add_le_add
  · exact (add_le_add (mul_le_mul_of_nonneg_right hx (sq_nonneg _)) hv).trans_eq
      (by unfold loss; field_simp)
  · apply le_of_eq
    field_simp

theorem mismatch (Y : Set ℕ) (hc : 0 < c) (hj : 0 < j) (hd : 0 < D)
    (hn : (2*D*j)*(8*D*j) ≤ N)
    (wide : ∀ n < N, 4*(N/(8*D*j)) ≤ n →
      c * (N/(8*D*j) : ℕ) ≤ (load A (N/(8*D*j)) n : ℝ))
    (hs : signal A D N ≤ η * N^2) (he : energy A N ≤ B * N^2) :
    ((dark (raise Y (2*D*j)) N).card : ℝ) ≤ loss B c η j * N + 2 * breach A Y N / c := by
  let M := N/(8*D*j)
  have ht : 0 < 8*D*j := by positivity
  have hx : 0 < 2*D*j := by positivity
  have hp := (Nat.mul_pos hx ht).trans_le hn
  have hu : 8*D*j*M ≤ N := Nat.mul_div_le _ _
  have hm : 2*D*j ≤ M := (Nat.le_div_iff_mul_le ht).mpr hn
  have hz : 4*M*j ≤ N := by
    calc
      _ = 4*j*M := by ring
      _ ≤ 8*D*j*M := by gcongr; omega
      _ ≤ _ := hu
  refine budget Y hc hj hp hx hm hz wide ?_
  have hb := bandpass (N:=N) A hj hd le_rfl hm (by omega)
  calc
    _ ≤ (2*(N : ℝ)+1) * swing A N M (2*D*j) := by
      unfold swing
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
    _ ≤ _ := hb
    _ ≤ 4*(η*N^2) + (2/(j : ℝ))^2 * (B*N^2) := by gcongr
    _ = _ := by ring

theorem raid (hc : 0 < c) (hj : 0 < j) (hd : 0 < D)
    (hn : (2*D*j)*(8*D*j) ≤ N)
    (wide : ∀ n < N, 4*(N/(8*D*j)) ≤ n →
      c * (N/(8*D*j) : ℕ) ≤ (load A (N/(8*D*j)) n : ℝ))
    (hs : signal A D N ≤ η * N^2) (he : energy A N ≤ B * N^2) :
    ((dark (raise A (2*D*j)) N).card : ℝ) ≤ loss B c η j * N := by
  simpa using mismatch A hc hj hd hn wide hs he

lemma lit {A : Set ℕ} (h : ∀ᶠ N in atTop, ((dark A N).card : ℝ) ≤ η * N) :
    1-η ≤ (A+A).lowerDensity := by
  apply lower_from_partial
  filter_upwards [h,eventually_gt_atTop 0] with N hn hp
  rw [partial_eq, le_div_iff₀ (by positivity)]
  have he : preCount (A+A) N + (dark A N).card = (N : ℝ) := by
    unfold preCount box dark
    exact_mod_cast (card_filter_add_card_filter_not (s:=range N) fun x => x ∈ A+A).trans
      (card_range _)
  nlinarith

end Erdos749.Tide
