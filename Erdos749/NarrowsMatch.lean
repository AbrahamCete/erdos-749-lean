import Erdos749.NarrowsSync

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

lemma epoch_step (i : ℕ) :
    epoch (i+1) = epoch i ∨ i+1 = 2^epoch (i+1) := by
  apply or_iff_not_imp_left.mpr
  intro h
  have hh := Nat.lt_of_le_of_ne (epoch_mono (Nat.le_succ i)) (Ne.symm h)
  have he := Nat.pow_le_pow_right (n := 2) (by decide) hh
  have := epoch_gt i
  have := epoch_le (Nat.succ_pos i)
  simp only [Nat.succ_eq_add_one] at *
  omega

lemma along (hn : Mature n) (i : ℕ) :
    grain n (i+1) = grain n i ∨ Aligned n (i+1) := by
  rcases lt_trichotomy (i+1) (frontier n) with hi|hi|hi
  · exact Or.inl (by rw [grain_new hi,grain_new (by omega : i < frontier n)])
  · exact Or.inr (hi.symm ▸ hn.align_frontier)
  have ht : frontier n ≤ i := by omega
  rw [grain_old hi.le,grain_old ht]
  rcases epoch_step i with he|he
  · rw [same_pitch he]; exact Or.inl rfl
  rcases lt_or_ge (i+1) (prior n) with hh|hh
  · rw [basePitch,max_eq_left (pitch_mono hh.le),max_eq_left (pitch_mono
      ((Nat.le_succ i).trans hh.le))]
    exact Or.inl rfl
  right
  rw [Aligned,grain_old hi.le,basePitch,max_eq_right (pitch_mono hh)]
  exact power_edge (he.symm ▸ Edge.of_pow _)

/-- Positions at which the two independent masks agree in the body. -/
def Match (l n i : ℕ) := Body l i ∧ Body n i ∧ grain l i = grain n i

lemma Match.swap (h : Match l n i) : Match n l i := ⟨h.2.1,h.1,h.2.2.symm⟩

lemma Match.aligned (h : Match l n i) : Aligned l i ↔ Aligned n i := by
  unfold Aligned; rw [h.2.2]

lemma Match.enter (hl : Mature l) (hn : Mature n) (h : Match l n (i+1)) (h' : ¬Match l n i) :
    Aligned n (i+1) := by
  by_cases hu : Body l i
  · by_cases hv : Body n i
    · rcases along hl i with he|he
      · rcases along hn i with hf|hf
        · exact False.elim (h' ⟨hu,hv,he.symm.trans (h.2.2.trans hf)⟩)
        exact hf
      exact h.aligned.mp he
    exact aligned_entry hn h.2.1 hv
  exact h.aligned.mp (aligned_entry hl h.1 hu)

lemma Match.after (hl : Mature l) (hn : Mature n) (hi : cove n ≤ i) (h : l ≤ n)
    (hu : Body l i) (hv : Body n i) : Match l n i :=
  ⟨hu,hv,by rw [immutable hl ((cove_mono h).trans hi),immutable hn hi]⟩

lemma Short.matching (h : Short l n) (hl : Mature l) (hn : Mature n)
    (hu : Body l i) (hv : Body n i) : Match l n i :=
  ⟨hu,hv,h.same_body hl hn hu⟩

end Erdos749.Narrows
