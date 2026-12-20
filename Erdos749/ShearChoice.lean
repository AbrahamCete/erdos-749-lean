import Erdos749.ShearCharge

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! A union bound over all shells on every finite horizon. Compactness
of the product of finite row spaces gives one infinite triangular array. -/

open Filter
variable {k N : ℕ}

def excess (N k : ℕ) :=
  univ.filter fun w : Draw N => quota k ≤ (eraseList (extend w) k).card

lemma markov (hn : k ≤ N) : (excess N k).card * 2^k ≤ Fintype.card (Draw N) := by
  have he : (excess N k).card * quota k ≤ ∑ w : Draw N, (eraseList (extend w) k).card := by
    calc
      _ = ∑ _w ∈ excess N k, quota k := by simp
      _ ≤ ∑ w ∈ excess N k, (eraseList (extend w) k).card :=
        sum_le_sum fun _ hw => (mem_filter.mp hw).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  apply le_of_mul_le_mul_right _ (quota_pos k)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ he).trans (erase_bound hn)

lemma excess_sum (h : k ≤ N+1) :
    (∑ i ∈ Ico k (N+1), (excess N i).card) * 2^k < 2 * Fintype.card (Draw N) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [Ico_self,sum_empty,zero_mul]
    exact Nat.mul_pos (by norm_num) Fintype.card_pos
  | of_succ k hk ih =>
    have he : Ico k (N+1) = insert k (Ico (k+1) (N+1)) := by ext i; simp; omega
    rw [he,sum_insert (by simp),add_mul]
    rw [pow_succ,← mul_assoc] at ih
    have := markov (show k ≤ N by omega)
    omega

theorem finite_choice (N : ℕ) :
    ∃ w : Table, ∀ k ∈ Icc 1 N, (eraseList w k).card < quota k := by
  let S := (Ico 1 (N+1)).biUnion (excess N)
  have he : S.card < (univ : Finset (Draw N)).card := by
    rw [card_univ]
    apply lt_of_le_of_lt card_biUnion_le
    have := excess_sum (show 1 ≤ N+1 by omega)
    rw [pow_one] at this
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨extend w,?_⟩
  intro k hk
  by_contra! h
  have := mem_Icc.mp hk
  exact hw (mem_biUnion.mpr ⟨k,mem_Ico.mpr (by omega),mem_filter.mpr ⟨mem_univ _,h⟩⟩)

lemma erase_congr {w v : Table} (h : ∀ i < k, w i = v i) : eraseList w k = eraseList v k := by
  unfold eraseList
  apply biUnion_congr rfl
  intro l _
  have he : charged w k l = charged v k l := by
    apply filter_congr
    intro T _
    simp only [trouble,upper]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [h i (mem_Ico.mp hi).2]
  rw [he]

local instance rowTopology (i : ℕ) : TopologicalSpace (Row i) := ⊥
local instance rowDiscrete (i : ℕ) : DiscreteTopology (Row i) := discreteTopology_bot _

theorem array_choice : ∃ w : Table, ∀ k ≥ 256, (eraseList w k).card < quota k := by
  choose v hv using finite_choice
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
  rw [← erase_congr (w := v (φ N)) (fun i hi => hN i (mem_range.mpr hi))]
  exact hv (φ N) k (mem_Icc.mpr ⟨by omega,hn.trans (hφ.id_le N)⟩)

theorem saved_many {w : Table} (hk : 256 ≤ k) (hw : (eraseList w k).card < quota k) :
    keep k ≤ (saved w k).card := by
  have hb := (bits_large hk).1
  have h₁ : quota k ≤ keep k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : keep k*2 ≤ (shell k).card := by
    apply le_trans _ (selected hk).many
    rw [keep,← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht := card_le_card_sdiff_add_card (s := shell k) (t := eraseList w k)
  unfold saved
  omega

end Erdos749.Shear
