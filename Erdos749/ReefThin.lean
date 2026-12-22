import Erdos749.ReefPorts

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- Fix the constant positions on a single uncountable set. Every remaining
position then has only countable fibres there. -/
theorem thin {ι : Type} (s : Finset ι) (f : ι → S → S)
    {X : Set S} (hx : ¬ X.Countable) :
    ∃ Y ⊆ X, ¬Y.Countable ∧ ∃ a : Finset ι, a ⊆ s ∧
      (∀ i ∈ a, ∀ z, {x ∈ Y | f i x = z}.Countable) ∧
      ∀ i ∈ s, i ∉ a → ∀ x ∈ Y, ∀ y ∈ Y, f i x = f i y := by
  induction s using Finset.induction_on generalizing X with
  | empty => exact ⟨X,Set.Subset.rfl,hx,∅,Finset.Subset.rfl,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Y,hy,hu,a,ha,ht,hf⟩ := ih hx
    by_cases h : ∀ z, {x ∈ Y | f i x = z}.Countable
    · refine ⟨Y,hy,hu,insert i a,insert_subset_insert i ha,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact h
        · exact ht j hj
      · intro j hj hn
        rw [mem_insert,not_or] at hn
        exact hf j ((mem_insert.mp hj).resolve_left hn.1) hn.2
    · obtain ⟨z,hz⟩ := not_forall.mp h
      refine ⟨{x ∈ Y | f i x = z},fun _ h => hy h.1,hz,a,ha.trans (subset_insert ..),?_,?_⟩
      · intro j hj t
        exact (ht j hj t).mono (by rintro x ⟨hx,h⟩; exact ⟨hx.1,h⟩)
      · intro j hj hn x hx y hy
        rcases mem_insert.mp hj with rfl|hj
        · exact hx.2.trans hy.2.symm
        · exact hf j hj hn x hx.1 y hy.1

variable {g : Pattern d n} (q : Pace)

def tagged (a : Bool → Finset (Fin n)) (j : g.Row) :=
  if j.2.1 ∈ a j.1 then 1 else 0

def due (g : Pattern d n) (a : Finset (Fin n)) := ∑ i ∈ a, g.width i

lemma tagged_total (a : Bool → Finset (Fin n)) :
    ∑ j : g.Row, tagged a j = due g (a true) + due g (a false) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sigma, Fintype.sum_sigma]
  simp [tagged,due,apply_ite Finset.card]

def readings (g : Pattern d n) (q : Pace) (a : Finset (Fin n)) (f : Fin n → S) :=
  a.biUnion fun i => q.orbitals (g.part i).natDegree (f i)

lemma readings_size (g : Pattern d n) (a : Finset (Fin n)) (f : Fin n → S) :
    (readings g q a f).card ≤ 2 * due g a := by
  unfold due readings
  rw [Finset.mul_sum]
  exact card_biUnion_le.trans (sum_le_sum fun i _ =>
    (q.orbital_size ..).trans_eq (g.span i))

lemma readings_clear {f : Fin n → S} {A : Subfield S} {a : Finset (Fin n)}
    (h : ∀ i ∈ a, InRoot g q i (f i))
    (hr : ∀ x ∈ readings g q a f, x ∈ A) {i : Fin n} (hi : i ∈ a) :
    q.clear A (f i) := by
  apply q.resume (g.law i) (h i hi).1
  · rw [(h i hi).2]; exact clear_one q A
  · exact fun x hx => hr x (mem_biUnion.mpr ⟨i,hi,hx⟩)

def glossary (q : Pace) (d : ℕ) (f : Fin n → S) :=
  univ.biUnion fun i => q.orbitals d (f i)

lemma glossary_size (d : ℕ) (f : Fin n → S) :
    (glossary q d f).card ≤ n*d := by
  simpa only [glossary,card_univ,Fintype.card_fin] using
    (card_biUnion_le_card_mul (univ : Finset (Fin n))
      (fun i => q.orbitals d (f i)) d (fun i _ => q.orbital_size ..))

lemma glossary_clear {f : Fin n → S} {A : Subfield S} (hd : 0 < d)
    (hf : ∀ i, f i ∈ q.field d) (h : ∀ x ∈ glossary q d f, x ∈ A)
    (i : Fin n) : q.clear A (f i) :=
  q.clear_of hd (hf i) (fun _ hx => h _ (mem_biUnion.mpr ⟨i,mem_univ i,hx⟩))

theorem narrow (v : Bool → Ports g) (f : Bool → S → Fin n → S)
    {X : Set S} (hx : ¬ X.Countable) :
    ∃ Y ⊆ X, ¬Y.Countable ∧ ∃ a : Bool → Finset (Fin n),
      (∀ b, a b ⊆ (v b).mask) ∧
      (∀ b, ∀ i ∈ a b, ∀ z, {x ∈ Y | f b x i = z}.Countable) ∧
      ∀ b, ∀ i ∈ (v b).mask, i ∉ a b → ∀ x ∈ Y, ∀ y ∈ Y, f b x i = f b y i := by
  let U := univ.filter (fun t : Bool × Fin n => t.2 ∈ (v t.1).mask)
  obtain ⟨Y,hY,hu,A,hA,ht,hf⟩ :=
    thin U (fun j x => f j.1 x j.2) hx
  let a := fun b => (v b).mask.filter (fun i => (b,i) ∈ A)
  refine ⟨Y,hY,hu,a,fun _ => filter_subset ..,?_,?_⟩
  · intro b i hi; exact ht _ (mem_filter.mp hi).2
  · intro b i hi hn
    exact hf (b,i) (mem_filter.mpr ⟨mem_univ _,hi⟩) (fun h => hn (mem_filter.mpr ⟨hi,h⟩))

lemma readings_all (g : Pattern d n) (q : Pace) (s : Finset (Fin n)) (f : Fin n → S) :
    (readings g q s f).card ≤ d := by
  apply (readings_size q g s f).trans
  exact (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (subset_univ s))).trans_eq g.room.symm

end Erdos749.Reef
