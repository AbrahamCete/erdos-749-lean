import Erdos749.SplitRows

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

open Shear
namespace Plan

variable {V W : Type} {P : Plan V} {Q : Plan W} {k N : ℕ}

def quota (P : Plan V) (k) := 2^(P.mass k-20*k)

lemma Valid.average (h : P.Valid) (hn : k ≤ N) :
    (∑ w : Draw N, (P.erase (extend w) k).card) * 2^k ≤ Fintype.card (Draw N) * P.quota k := by
  have hh (w : Draw N) :
      (P.erase (extend w) k).card ≤ ∑ l ∈ Icc start k, (P.marked (extend w) k l).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have he := sum_le_sum (s := univ) (fun w _ => hh w)
  rw [sum_comm] at he
  have hx := sum_le_sum (s := Icc start k) (fun l hl =>
    h.per_pair hn (mem_Icc.mp hl).1 (mem_Icc.mp hl).2)
  rw [← sum_mul,sum_const,smul_eq_mul,Nat.card_Icc] at hx
  have hs : k+1-start ≤ 2^k := by have := Nat.lt_two_pow_self (n := k); omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^k)
  rw [mul_assoc, ← pow_add, ← two_mul]
  exact ((Nat.mul_le_mul_right _ he).trans hx).trans
    ((Nat.mul_le_mul_right _ hs).trans_eq (mul_comm _ _))

def bad (P : Plan V) (N k : ℕ) :=
  univ.filter fun w : Draw N => P.quota k ≤ (P.erase (extend w) k).card

lemma Valid.markov (h : P.Valid) (hn : k ≤ N) :
    (P.bad N k).card * 2^k ≤ Fintype.card (Draw N) := by
  have he : (P.bad N k).card * P.quota k ≤ ∑ w : Draw N, (P.erase (extend w) k).card := by
    calc
      _ = ∑ _w ∈ P.bad N k, P.quota k := by simp
      _ ≤ ∑ w ∈ P.bad N k, (P.erase (extend w) k).card :=
        sum_le_sum fun _ hw => (mem_filter.mp hw).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  apply le_of_mul_le_mul_right _ (by unfold quota; positivity : 0 < P.quota k)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ he).trans (h.average hn)

lemma Valid.tail (h : P.Valid) (hn : k ≤ N+1) :
    (∑ i ∈ Ico k (N+1), (P.bad N i).card) * 2^k < 2 * Fintype.card (Draw N) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [Ico_self,sum_empty,zero_mul]
    exact Nat.mul_pos (by norm_num) Fintype.card_pos
  | of_succ k hk ih =>
    have he : Ico k (N+1) = insert k (Ico (k+1) (N+1)) := by ext i; simp; omega
    rw [he,sum_insert (by simp),add_mul]
    rw [pow_succ,← mul_assoc] at ih
    have := h.markov (show k ≤ N by omega)
    omega

def fits (P : Plan V) (w : Table) (k) := (P.erase w k).card < P.quota k

theorem finite_choice (h : P.Valid) (j : Q.Valid) (N : ℕ) :
    ∃ w : Table, ∀ k ∈ Icc start N, P.fits w k ∧ Q.fits w k := by
  let T (M : ℕ → Finset (Draw (N+2))) := (Ico 2 (N+2+1)).biUnion M
  have he : (T (P.bad (N+2)) ∪ T (Q.bad (N+2))).card < (univ : Finset (Draw (N+2))).card := by
    rw [card_univ]
    refine lt_of_le_of_lt (card_union_le _ _) (lt_of_le_of_lt
      (Nat.add_le_add card_biUnion_le card_biUnion_le) ?_)
    have hp := h.tail (show 2 ≤ N+2+1 by omega)
    have hq := j.tail (show 2 ≤ N+2+1 by omega)
    norm_num only [show (2:ℕ)^2 = 4 by norm_num] at hp hq
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨extend w,?_⟩
  intro k hk
  have h₀ : k ∈ Ico 2 (N+2+1) := by
    have := mem_Icc.mp hk
    have : 2 ≤ start := by decide
    rw [mem_Ico]; omega
  constructor
  · exact lt_of_not_ge fun hx => hw (mem_union_left _
      (mem_biUnion.mpr ⟨k,h₀,mem_filter.mpr ⟨mem_univ _,hx⟩⟩))
  · exact lt_of_not_ge fun hx => hw (mem_union_right _
      (mem_biUnion.mpr ⟨k,h₀,mem_filter.mpr ⟨mem_univ _,hx⟩⟩))

lemma congr (P : Plan V) {w v : Table} (h : ∀ i < k, w i = v i) :
    P.erase w k = P.erase v k := by
  unfold erase
  apply biUnion_congr rfl
  intro l _
  have he : P.marked w k l = P.marked v k l := by
    apply filter_congr
    intro T _
    simp only [trouble,upper]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [h i (mem_Ico.mp hi).2]
  rw [he]

local instance rowTopology (i : ℕ) : TopologicalSpace (Row i) := ⊥
local instance rowDiscrete (i : ℕ) : DiscreteTopology (Row i) := discreteTopology_bot _

theorem choice (h : P.Valid) (j : Q.Valid) :
    ∃ w : Table, ∀ k ≥ start, P.fits w k ∧ Q.fits w k := by
  choose v hv using finite_choice h j
  obtain ⟨w,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq
    (fun N => Set.mem_univ (v N))
  refine ⟨w,?_⟩
  intro k hk
  have he : ∀ᶠ N in atTop, ∀ i ∈ range k, v (φ N) i = w i := by
    apply (eventually_all_finset _).mpr
    intro i _
    have hi := tendsto_pi_nhds.mp ht i
    rw [nhds_discrete] at hi
    exact tendsto_pure.mp hi
  obtain ⟨N,hN,hn⟩ := (he.and (eventually_ge_atTop k)).exists
  have hg (i) (hi : i < k) := hN i (mem_range.mpr hi)
  unfold fits
  rw [← P.congr hg,← Q.congr hg]
  exact hv (φ N) k (mem_Icc.mpr ⟨hk,hn.trans (hφ.id_le N)⟩)

end Plan

end Erdos749.Split
