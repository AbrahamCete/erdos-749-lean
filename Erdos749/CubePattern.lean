import Erdos749.CubeFiber

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
Choose the pattern group with the largest product of coordinate
weights. Its number of choices pays simultaneously for all active
coordinates, even when those weights are very different.
-/

def penalty (w : I → ℕ) (f : I → Pattern) (i : I) := if f i = ∅ then 1 else w i
def loss (w : I → ℕ) (f : I → Pattern) := ∏ i, penalty w f i
def share (w : I → ℕ) (f : I → Pattern) (g : Pattern) := ∏ i ∈ block f g, penalty w f i

variable {w : I → ℕ} {f : I → Pattern}

omit [Fintype I] in
lemma penalty_pos (hw : ∀ i, 1 < w i) (f : I → Pattern) (i : I) :
    0 < penalty w f i := by
  have := hw i
  unfold penalty
  split <;> omega

lemma active_gain (hw : ∀ i, 1 < w i) (hh : ∀ i, f i ≠ univ) (hne : ∃ i, f i ≠ ∅) :
    ∃ g : Pattern, g.Nonempty ∧ g ≠ univ ∧ loss w f ≤ (share w f g)^16 := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨g,_,hg⟩ := exists_max_image univ (share w f) univ_nonempty
  have ht : 1 < share w f g := by
    have hu : penalty w f i ≤ share w f (f i) := by
      exact single_le_prod (fun j _ => penalty_pos hw f j) (show i ∈ block f (f i) by simp [block])
    exact (show 1 < penalty w f i by simpa [penalty,hi] using hw i).trans_le
      (hu.trans (hg (f i) (mem_univ _)))
  refine ⟨g,nonempty_iff_ne_empty.mpr ?_,?_,?_⟩
  · intro he
    subst g
    apply ht.not_ge
    have hu : share w f ∅ = 1 := prod_eq_one (fun j hj => by
      simp only [penalty,(mem_filter.mp hj).2,ite_true])
    exact hu.le
  · intro he
    subst g
    have hu : block f univ = ∅ := by
      ext j
      simp [block,hh j]
    simp [share,hu] at ht
  · have he : ∏ c : Pattern, share w f c = loss w f :=
      prod_fiberwise univ f (penalty w f)
    rw [← he]
    exact (prod_le_prod hg).trans_eq (by rw [prod_const]; congr)

lemma pattern_gain (hw : ∀ i, 1 < w i) {x : Choice P} (hx : x ∈ forbidden P f) :
    ∃ g : Pattern, g.Nonempty ∧ g ≠ univ ∧ loss w f ≤ (share w f g)^16 := by
  obtain ⟨hb,hh⟩ := (mem_filter.mp hx).2
  have hne : ∃ i, f i ≠ ∅ := by
    by_contra! h
    exact hb.2.1 (by simp [entry,row,h])
  exact active_gain hw hh hne

lemma bad_count (hp : Pools P) (hw : ∀ i, 1 < w i) (hP : ∀ i, w i ^ 16 ≤ (P i).card)
    (f : I → Pattern) :
    (forbidden P f).card * loss w f ≤ Fintype.card (Choice P) := by
  by_cases h : (forbidden P f).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨g,hg,hg',he⟩ := pattern_gain hw hx
    refine LE.le.trans ?_ (bad_fiber hp f hg hg')
    apply Nat.mul_le_mul_left
    apply he.trans
    unfold share
    rw [← prod_pow]
    apply Finset.prod_le_prod
    intro i hi
    have ht : f i ≠ ∅ := (mem_filter.mp hi).2 ▸ hg.ne_empty
    simpa [penalty,ht] using hP i
  · simp [not_nonempty_iff_eq_empty.mp h]

end Erdos749.Cube
