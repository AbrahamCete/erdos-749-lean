import Erdos749.CubeProfile

/-!
One common product expectation certifies every target separately, without
a delayed start. A different polynomial and arbitrary signed coefficients
may be used at each target. This does not produce a simultaneously good set.
-/

open Finset AdditiveCombinatorics
noncomputable section
namespace Erdos749.Moment

def cap (d : ℕ) := 2*bound (floorSize d) d + 1

lemma cap_eq (d : ℕ) : cap d = 530*d+1127 := by unfold cap bound floorSize; omega

def good (d n : ℕ) (F : Finset ℕ) :=
  1 ≤ sumRep (F : Set ℕ) n ∧ sumRep (F : Set ℕ) n ≤ cap d

lemma diag_le (n F) : diag n F ≤ 1 := by unfold diag; split <;> simp

lemma count_good {n d : ℕ} {F : Finset ℕ}
    (h : 0 < count n F ∧ count n F ≤ bound (floorSize d) d) : good d n F := by
  unfold good cap
  rw [ordered]
  have := diag_le n F
  omega

lemma seed_good {n d : ℕ} {F : Finset ℕ} (h : n < floorSize d) (h₀ : 0 ∈ F) (hn : n ∈ F) :
    good d n F := by
  unfold good cap
  rw [ordered]
  have hh := hit_bound n F
  have hd := diag_le n F
  unfold bound
  by_cases he : n = 0
  · subst n
    rw [show diag 0 F = 1 by simp [diag,h₀]]
    omega
  · have hh' : 0 < count n F := by
      exact card_pos.mpr ⟨0,mem_filter.mpr ⟨(slot _ _).mpr (by omega),h₀,by simpa using hn⟩⟩
    omega

lemma full_weight {n d N : ℕ} {F : Finset ℕ} (hn : n < N) (hs : n < floorSize d)
    (hw : (envelope (floorSize d)).wt (range N) F ≠ 0) : n ∈ F := by
  by_contra ht
  apply hw
  unfold Coin.wt
  have he := prod_eq_zero (s := range N \ F) (f := fun i => 1-(envelope (floorSize d)).p i)
    (mem_sdiff.mpr ⟨mem_range.mpr hn,ht⟩) (by rw [envelope_one hs,sub_self])
  rw [he,mul_zero]

lemma pay {d n : ℕ} {f : Finset ℕ → ℝ} (F : Finset ℕ) (h : good d n F → 0 ≤ f F) :
    safe (bound (floorSize d) d) n f F ≤
      f F + miss n f F + high (bound (floorSize d) d) n f F := by
  unfold safe miss high
  have he : hits n F = ∅ ↔ count n F = 0 := card_eq_zero.symm
  simp only [he]
  by_cases hh : 0 < count n F ∧ count n F ≤ bound (floorSize d) d
  · rw [ite_eq_left hh,abs_of_nonneg (h (count_good hh)),ite_eq_right (by omega : count n F ≠ 0),
      ite_eq_right (not_lt.mpr hh.2)]
    simp
  rw [ite_eq_right hh]
  split_ifs <;> first | omega | linarith [neg_le_abs (f F),abs_nonneg (f F)]

/-- A dual valid at every target, using the very same product draw. -/
theorem one_fibre {d n N : ℕ} {f : Finset ℕ → ℝ} (hn : n < N) (hc : Cube n d f)
    (h : ∀ F ⊆ range N, good d n F → 0 ≤ f F) :
    0 ≤ (envelope (floorSize d)).E (range N) f := by
  let M := floorSize d
  let b := envelope M
  by_cases hs : n < M
  · apply sum_nonneg
    intro F hF
    by_cases hw : b.wt (range N) F = 0
    · rw [hw,zero_mul]
    exact mul_nonneg (b.wt_pos _ _) (h F (mem_powerset.mp hF) (seed_good hs
      (full_weight (by omega : 0 < N) (by omega : 0 < M) hw) (full_weight hn hs hw)))
  have hb := bottom b hc (by unfold bound; omega : d+1 ≤ bound M d)
    (lower_total d n (le_of_not_gt hs)) hn
  have ht := top b hc (upper_total M n) hn (fun _ => envelope_third) (fun _ => envelope_quarter)
  have he := b.mono_on (range N) fun F hF => pay F (h F hF)
  rw [Coin.add,Coin.add] at he
  change 0 ≤ b.E (range N) f
  change b.E (range N) (safe (bound M d) n f) ≤
    b.E (range N) f + b.E (range N) (miss n f) + b.E (range N) (high (bound M d) n f) at he
  linarith only [he,hb,ht]

lemma Coin.maximizer (b : Coin) (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    ∃ F ⊆ S, b.E S f ≤ f F := by
  obtain ⟨F,hF,hh⟩ := b.choose S (fun F => (-1) * f F)
  rw [Coin.scale] at hh
  exact ⟨F,hF,by linarith⟩

/-- No contradiction at cap 530d+1127 by summing degree-d local scores:
a strict negative total cannot hold on *all* sets. -/
theorem no_separation {d N : ℕ} (f : ℕ → Finset ℕ → ℝ)
    (hc : ∀ n < N, Cube n d (f n))
    (h : ∀ n < N, ∀ F ⊆ range N, good d n F → 0 ≤ f n F) :
    ∃ F ⊆ range N, 0 ≤ ∑ n ∈ range N, f n F := by
  let b := envelope (floorSize d)
  obtain ⟨F,hF,hh⟩ := b.maximizer (range N) fun F => ∑ n ∈ range N, f n F
  rw [Coin.sum] at hh
  refine ⟨F,hF,le_trans (sum_nonneg ?_) hh⟩
  intro n hn
  rw [mem_range] at hn
  exact one_fibre hn (hc _ hn) (h _ hn)

end Erdos749.Moment
