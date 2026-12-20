import Erdos749.MarkedNecessity

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! A necessary condition on true vertex marginals, through degree six.
The distribution can be different at each target, even on a different
finite horizon. Its one-vertex probabilities must be common. -/

variable {a : Coin} {n N g : ℕ} {v : Weights} {H : Seq}

structure Vertices (a : Coin) (n N : ℕ) (v : Weights) : Prop where
  length : n < N
  pos : ∀ F ⊆ range N, 0 ≤ v F
  cap : ∀ F ⊆ range N, 9 < sumRep (↑F : Set ℕ) n → v F = 0
  match6 : ∀ U ⊆ range N, U.card ≤ 6 →
    ∑ F ∈ (range N).powerset, v F * test U F = ∏ i ∈ U, a.p i

def missed (n N : ℕ) (v : Weights) :=
  ∑ F ∈ (range N).powerset, if sumRep (↑F : Set ℕ) n = 0 then v F else 0

def project (n N : ℕ) (v : Weights) (S : Finset ℕ) :=
  ∑ F ∈ (range N).powerset with hits n F = S, v F

lemma Vertices.project (h : Vertices a n N v) : Law a 4 n (project n N v) := by
  constructor
  · intro S _
    exact sum_nonneg fun F hF => h.pos _ (mem_powerset.mp (mem_filter.mp hF).1)
  · intro S _ hs
    refine sum_eq_zero fun F hF => h.cap _ (mem_powerset.mp (mem_filter.mp hF).1) ?_
    rw [ordered,count,(mem_filter.mp hF).2]
    omega
  · intro U hu hc
    have hh : (ends n U).card ≤ 6 := by
      unfold ends
      exact (card_union_le _ _).trans ((Nat.add_le_add (le_refl _) card_image_le).trans
        (by omega))
    have ht (F : Finset ℕ) (_ : F ∈ (range N).powerset) : hits n F ∈ (slots n).powerset :=
      mem_powerset.mpr (filter_subset _ _)
    unfold Coin.cost Coin.prob
    rw [← ends_prod hu,← h.match6 _ (ends_range h.length hu) hh,
      ← sum_fiberwise_of_maps_to ht]
    refine sum_congr rfl fun S _ => ?_
    rw [Marked.project,Finset.sum_mul]
    refine sum_congr rfl fun F hF => ?_
    simp only [test,ends_sub hu,(mem_filter.mp hF).2]

lemma Vertices.center (h : Vertices a n N v) :
    (∑ F ∈ (range N).powerset, if n%2 = 0 ∧ n/2 ∈ F then v F else 0) = midProb a n := by
  by_cases hn : n%2 = 0
  · have hh := h.match6 {n/2} (singleton_subset_iff.mpr (mem_range.mpr
      (by have := h.length; omega))) (by simp)
    simpa [midProb,hn,test,mul_ite] using hh
  · simp [hn,midProb]

lemma Vertices.loss (h : Vertices a n N v) :
    Marked.project n N v ∅ ≤ missed n N v + midProb a n := by
  rw [← h.center,Marked.project,sum_filter,missed,← sum_add_distrib]
  refine sum_le_sum fun F hF => ?_
  have hp := h.pos _ (mem_powerset.mp hF)
  by_cases hh : hits n F = ∅
  · rw [ordered,count,hh,card_empty,Moment.diag]
    split_ifs <;> norm_num at *
  · rw [ite_eq_right hh]
    split_ifs <;> linarith

theorem degree_six (ha : Tendsto a.p atTop (𝓝 0)) (hH : ∀ n, 0 ≤ H n)
    (h : ∀ᶠ n in atTop, ∃ N v, Vertices a n N v ∧ missed n N v ≤ H n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*(log N)^2 ≤ ∑ n ∈ range N, H n := by
  refine log_holes ha hH ?_
  filter_upwards [h] with n hn
  obtain ⟨N,v,hv,hh⟩ := hn
  exact ⟨_,hv.project,hv.loss.trans (add_le_add_left hh _)⟩

def Possible (g : ℕ) : Prop :=
  ∃ a : Coin, Tendsto a.p atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ w, Law a g n w ∧ w ∅ = 0

lemma not_four (hg : g ≤ 4) : ¬Possible g := by
  rintro ⟨a,ha,h⟩
  have hh : ∀ᶠ n in atTop, ∃ w, Law a 4 n w ∧ w ∅ ≤ 0 + midProb a n := by
    filter_upwards [h] with n hn
    obtain ⟨w,hw,he⟩ := hn
    exact ⟨w,⟨hw.pos,fun _ hs hc => hw.cap _ hs (hg.trans_lt hc),hw.match3⟩,
      by rw [he,zero_add]; exact (mid_range a n).1⟩
  obtain ⟨c,hc,hu⟩ := log_holes (H := fun _ => 0) ha (fun _ => le_rfl) hh
  obtain ⟨N,hN,hi⟩ := ((eventually_gt_atTop 1).and hu).exists
  have ht := log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  simp only [sum_const_zero] at hi
  exact (not_lt_of_ge hi) (by positivity)

end Erdos749.Moment.Marked
