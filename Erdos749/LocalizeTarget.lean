import Erdos749.LocalizeOperator

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! The localizing bound holds for every target, including those past
the horizon of the Boolean variables. Coverage is demanded below that
horizon. The strict-pair cap four is precisely ordered cap nine. -/

variable {a : Coin} {n N : ℕ} {δ : ℝ} {P : M}

def eligible (n N : ℕ) := (slots n).filter fun i => duo n i ⊆ range N

def strict (n : ℕ) : M := fun F => count n F

lemma cap (n) (F : V) : strict n F ≤ 4 ↔ sumRep (↑F : Set ℕ) n ≤ 9 := by
  rw [strict,ordered,Nat.cast_le_ofNat]
  unfold diag
  split_ifs <;> omega

lemma early (hn : n < N) : eligible n N = slots n := by
  apply filter_true_of_mem
  intro i hi
  have := (slot n i).mp hi
  exact insert_subset (mem_range.mpr (by omega)) (singleton_subset_iff.mpr (mem_range.mpr (by omega)))

lemma frame (n N : ℕ) : Frame n (range N) (eligible n N) :=
  ⟨filter_subset _ _,fun _ hi => (mem_filter.mp hi).2⟩

lemma read_strict (n) {F : V} (hF : F ⊆ range N) :
    active n (eligible n N) F = strict n F := by
  have he : (eligible n N).filter (fun i => duo n i ⊆ F) = hits n F := by
    ext i
    simp only [eligible,hits,mem_filter]
    constructor
    · exact fun ⟨⟨hi,_⟩,hh⟩ => ⟨hi,hh (by simp [duo]),hh (by simp [duo])⟩
    · rintro ⟨hi,ha,hb⟩
      have hh : duo n i ⊆ F := insert_subset ha (singleton_subset_iff.mpr hb)
      exact ⟨⟨hi,hh.trans hF⟩,hh⟩
  simp only [active,Finset.sum_apply,Marked.test,sum_boole,he,strict,count]

lemma frame_nonneg (ha : Fits a δ) (n N : ℕ) (c : M) :
    0 ≤ Octa.E a (range N) (cubic (range N) c ^ 2 * active n (eligible n N)) := by
  rw [active,Finset.mul_sum,map_sum]
  have h := frame n N
  refine sum_nonneg fun i hi => given_nonneg c (h.leg i hi) (h.size hi)
    ha.tiny ha.mass ?_
  nlinarith only [ha.pos,ha.small]

theorem localized_reserve {τ : ℝ} (ha : Fits a δ) (hP : Exposure.Polynomial 3 N P) (n)
    (hτ : 0 ≤ τ) (hh : a.total n ≤ 2-64*δ-τ) :
    let E := Octa.E a (range N)
    0 ≤ E (P ^ 2 * strict n) ∧ E (P ^ 2 * strict n) ≤ (4-τ)*E (P ^ 2) ∧
    (n < N → 2-128*δ ≤ a.total n → (1-165*δ)*E (P ^ 2) ≤ E (P ^ 2 * strict n)) := by
  obtain ⟨c,hc⟩ := hP
  have he (F : V) (hF : F ⊆ range N) : P F = cubic (range N) c F := by
    rw [hc _ hF]
    simp only [cubic,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have hs : Octa.E a (range N) (P^2) = Octa.E a (range N) (cubic (range N) c^2) := by
    apply Octa.cong
    intro F hF
    simp only [Pi.pow_apply,he _ hF]
  have ht : Octa.E a (range N) (P^2 * strict n) =
      Octa.E a (range N) (cubic (range N) c^2 * active n (eligible n N)) := by
    apply Octa.cong
    intro F hF
    simp only [Pi.mul_apply,Pi.pow_apply,he _ hF,read_strict n hF]
  dsimp only
  rw [hs,ht]
  have hb := (frame n N).operator ha c hτ hh
  refine ⟨frame_nonneg ha n N c,hb.1,fun hn hh => hb.2 ?_⟩
  rwa [early hn]

theorem localized (ha : Fits a δ) (hP : Exposure.Polynomial 3 N P) (n) :
    let E := Octa.E a (range N)
    0 ≤ E (P ^ 2 * strict n) ∧ E (P ^ 2 * strict n) ≤ 4*E (P ^ 2) ∧
    (n < N → 2-128*δ ≤ a.total n → (1-165*δ)*E (P ^ 2) ≤ E (P ^ 2 * strict n)) := by
  simpa only [sub_zero] using localized_reserve ha hP n (le_refl 0)
    (by simpa only [sub_zero] using ha.total n)

end Erdos749.Moment.Localize
