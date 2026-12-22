import Erdos749.TideWeight

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
variable {B η : ℝ}

/-- The fourth moment *beyond* any fixed multiple of edge plus
white noise, restricted to an intermediate band. -/
def storm (A : Set ℕ) (B : ℝ) (D N : ℕ) :=
  ∑ k ∈ belt (2*N+1) D, max 0 (‖wave A (N:=N) k‖^4 - B * weight N (freq k))

lemma trim (A : Set ℕ) (hb : 0 ≤ B) (hd : 0 < D) (hn : 0 < N) (hw : D*D ≤ 2*N+1) :
    signal A D N ≤ storm A B D N + (10*B/D) * N^2 := by
  have he : B * ∑ i ∈ belt (2*N+1) D, weight N (freq i) ≤ (10*B/D) * N^2 :=
    (mul_le_mul_of_nonneg_left (weight_sum hd hn hw) hb).trans_eq (by ring)
  apply le_trans _ (add_le_add_right he (storm A B D N))
  rw [storm, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun k _ => sub_le_iff_le_add.mp (le_max_right _ _)

lemma belt_anti (N : ℕ) (h : i ≤ j) :
    belt (2*N+1) j ⊆ belt (2*N+1) i := by
  intro k hk
  obtain ⟨hl,hu⟩ := (mem_filter.mp hk).2
  exact mem_filter.mpr ⟨mem_univ _,h.trans hl,(Nat.mul_le_mul_right _ h).trans hu⟩

lemma storm_anti (A : Set ℕ) (B : ℝ) (N : ℕ) (h : i ≤ j) :
    storm A B j N ≤ storm A B i N :=
  sum_le_sum_of_subset_of_nonneg (belt_anti N h) (fun _ _ _ => le_max_left ..)

lemma dodge (hb : 0 ≤ B) (hη : 0 < η) (hd : 0 < D)
    (h : ∀ᶠ N in atTop, storm A B D N ≤ η * N^2) :
    Quiet A (2*η) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (10*B/η)
  let d := max D l
  have hx : 0 < d := hd.trans_le (le_max_left ..)
  have hy : 10*B/(d : ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity),mul_comm η]
    exact (div_le_iff₀ hη).mp
      (hl.le.trans (Nat.cast_le.mpr (le_max_right D l)))
  refine ⟨d,hx,?_⟩
  filter_upwards [h,eventually_ge_atTop (d*d),eventually_gt_atTop 0] with N hn hw hp
  apply (trim A hb hx hp (by omega)).trans
  exact (add_le_add ((storm_anti A B N (le_max_left D l)).trans hn)
    (mul_le_mul_of_nonneg_right hy (sq_nonneg _))).trans_eq (by ring)

/-- Uniform integrability of the outliers suffices. The two parameters
may depend arbitrarily on the requested error. -/
theorem tight_iff : Tight A ↔ ∀ η : ℝ, 0 < η → ∃ (B : ℝ) (D : ℕ),
    0 ≤ B ∧ 0 < D ∧ ∀ᶠ N in atTop, storm A B D N ≤ η * N^2 := by
  constructor
  · intro h η hη
    obtain ⟨D,hd,hs⟩ := h η hη
    refine ⟨0,D,le_rfl,hd,?_⟩
    filter_upwards [hs] with N hn
    simpa [signal,storm,max_eq_right (by positivity : 0 ≤ ‖_‖^4)] using hn
  · intro h η hη
    obtain ⟨B,D,hb,hd,hs⟩ := h (η/2) (half_pos hη)
    simpa [show 2*(η/2)=η by ring] using dodge hb (half_pos hη) hd hs

def Diffuse (A : Set ℕ) (B : ℝ) (D : ℕ) :=
  ∀ᶠ N in atTop, ∀ k ∈ belt (2*N+1) D, ‖wave A (N:=N) k‖^4 ≤ B*weight N (freq k)

theorem Diffuse.tight (h : Diffuse A B D) (hb : 0 ≤ B) (hd : 0 < D) : Tight A := by
  rw [tight_iff]
  intro η hη
  refine ⟨B,D,hb,hd,?_⟩
  filter_upwards [h] with N hN
  have he : storm A B D N = 0 := by
    apply sum_eq_zero
    intro k hk
    exact max_eq_left (sub_nonpos.mpr (hN k hk))
  rw [he]
  positivity

end Erdos749.Tide
