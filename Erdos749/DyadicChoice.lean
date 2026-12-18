import Erdos749.DyadicReduce

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
Pay for all exponent patterns with eight of the nine powers gained
by a large pattern class. One power remains to sum over supports.
-/

def events (P : I → Finset ℕ) (w : I → ℕ) (f : I → Pattern) :=
  univ.biUnion (fun e : Fin 4 → Fin ((loss w f)^2) => slice P f (fun j => e j))

variable {w : I → ℕ}

lemma event_bound (hp : Pools P) (hw : ∀ i, 1 < w i)
    (hP : ∀ i, w i ^ 144 ≤ (P i).card) (f : I → Pattern) :
    (events P w f).card * loss w f ≤ Fintype.card (Choice P) := by
  let E := Fin 4 → Fin ((loss w f)^2)
  have he : Fintype.card E = (loss w f)^8 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
  have hl : 0 < loss w f := prod_pos fun i _ => penalty_pos hw f i
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hl 8)
  rw [mul_assoc,← pow_succ']
  refine (Nat.mul_le_mul_right _ (card_biUnion_le (s := (univ : Finset E))
    (t := fun e => slice P f (fun j => e j)))).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun e _ => slice_bound hp hw hP f (fun j => (e j).val))).trans_eq ?_
  rw [sum_const,card_univ,he,smul_eq_mul,mul_comm]

theorem finite_selection (hp : Pools P) (hw : ∀ i, 4096 ≤ w i)
    (hP : ∀ i, w i ^ 144 ≤ (P i).card) (hu : ∀ i, ∀ u ∈ P i, u ≤ w i^512)
    (ht : ∑ i, (15:ℝ)/w i < log 2) :
    ∃ x : Choice P, ∀ e f, ¬BadAt e x f := by
  have hw' (i) := (show 1 < 4096 by decide).trans_le (hw i)
  have hn (i : I) : 0 < (P i).card :=
    (pow_pos (lt_trans (by decide : 0 < 1) (hw' i)) 144).trans_le (hP i)
  obtain ⟨x,hx⟩ := union_choice hw' hn ht (events P w) (event_bound hp hw' hP)
  refine ⟨x,?_⟩
  intro e f hf
  obtain ⟨b,hb,hb'⟩ := normalize hp hf
  obtain ⟨i,hi⟩ := active_at hb'
  have hne : reduced f ≠ (fun _ => ∅) := fun he => hi (congrFun he i)
  let c : Fin 4 → Fin ((loss w (reduced f))^2) := fun j => ⟨b j,bounded_profile hp hw hu hb' hb j⟩
  exact hx _ hne (mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,hb',reduced_proper f⟩⟩)

end Erdos749.Dyadic
