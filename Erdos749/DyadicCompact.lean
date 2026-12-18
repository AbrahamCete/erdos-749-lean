import Erdos749.DyadicChoice
import Erdos749.CubeCompact

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

/-!
Compactness yields one infinite choice obeying infinitely many
constraints in each finite set of coordinates.
-/

def weight (i : ℕ) := 4*toll i

lemma weight_big (i : ℕ) : 4096 ≤ weight i := by
  unfold weight toll
  nlinarith

lemma weight_sum (n : ℕ) : ∑ i : Fin n, (15:ℝ)/weight i < log 2 := by
  refine lt_of_le_of_lt (sum_le_sum ?_) (toll_sum n)
  intro i _
  have hp := toll_big i
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by unfold weight; push_cast; linarith [show (0:ℝ) ≤ toll i by positivity])

def safe (P : ℕ → Finset ℕ) (n : ℕ) : Set (Choice P) :=
  {x | ∀ A : Fin 4 → Finset ℕ, (∀ j, A j ⊆ range n) →
    ∀ e : Four, ¬clash (scaled e (fun j => mult x (A j)))}

lemma safe_closed (P : ℕ → Finset ℕ) (n : ℕ) : IsClosed (safe P n) := by
  unfold safe
  rw [Set.ofPred_forall]
  refine isClosed_iInter ?_
  intro A
  let f := fun x : Choice P => fun i : Fin 4 => mult x (A i)
  have hc : Continuous f := by
    refine continuous_pi fun i => continuous_finsetProd _ ?_
    intro j _
    exact continuous_subtype_val.comp (continuous_apply j)
  let S : Set Four := {u | (∀ j, A j ⊆ range n) → ∀ e : Four, ¬clash (scaled e u)}
  exact (isClosed_discrete S).preimage hc

lemma safe_decreasing (P : ℕ → Finset ℕ) (i : ℕ) : safe P (i+1) ⊆ safe P i := by
  intro x hx A ha
  exact hx A (fun j => (ha j).trans (range_mono (Nat.le_succ i)))

variable {P : ℕ → Finset ℕ}

lemma safe_nonempty (hp : Pools P) (hb : ∀ i, weight i^144 ≤ (P i).card)
    (hu : ∀ i, ∀ u ∈ P i, u ≤ weight i^512) (n : ℕ) :
    (safe P n).Nonempty := by
  have hp' : Pools (first P n) := by
    refine ⟨fun i => hp.prime i,?_⟩
    exact fun i j q hi hj => Fin.ext (hp.separate i j q hi hj)
  obtain ⟨y,hy⟩ := finite_selection hp' (w := fun i : Fin n => weight i)
    (fun i => weight_big i) (fun i => hb i) (fun i => hu i) (weight_sum n)
  have hn (i : ℕ) : (P i).Nonempty :=
    card_pos.mp ((pow_pos (lt_of_lt_of_le (by decide : 0 < 4096) (weight_big i)) 144).trans_le (hb i))
  let x : Choice P := fun i => if hi : i < n then y ⟨i,hi⟩ else ⟨(P i).min' (hn i),min'_mem _ _⟩
  have hx : Cube.cut x n = y := by funext i; simp [Cube.cut,x,i.isLt]
  refine ⟨x,?_⟩
  intro A ha e
  have hh : entry y (word A n) = fun j => mult x (A j) := by
    rw [← hx]
    exact funext fun j => word_entry x A j (ha j)
  exact hh ▸ (show ¬clash (scaled e (entry y (word A n))) from hy e _)

def family (x : ℕ → ℕ) := {u : ℕ | ∃ e : ℕ, ∃ S : Finset ℕ, 2^e*(∏ i ∈ S, x i) = u}

theorem selection (hp : Pools P) (hb : ∀ i, weight i^144 ≤ (P i).card)
    (hu : ∀ i, ∀ u ∈ P i, u ≤ weight i^512) :
    ∃ x : ℕ → ℕ, (∀ i, x i ∈ P i) ∧ Sidon (family x) := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (safe P)
    (safe_decreasing _) (safe_nonempty hp hb hu) (safe_closed P 0).isCompact (safe_closed _)
  refine ⟨fun i => (x i).val,fun i => (x i).property,?_⟩
  rintro _ ⟨u,a,rfl⟩ _ ⟨v,b,rfl⟩ _ ⟨w,c,rfl⟩ _ ⟨z,d,rfl⟩ he
  let S := ![a,b,c,d]
  obtain ⟨n,hn⟩ := exists_nat_subset_range (univ.biUnion S)
  by_contra! h
  exact (Set.mem_iInter.mp hx n) S (fun j => fun i hi =>
    hn (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)) ![u,v,w,z] ⟨he,h⟩

end Erdos749.Dyadic
