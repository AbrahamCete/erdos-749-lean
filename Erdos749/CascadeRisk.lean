import Erdos749.CascadeWord

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Uniform finite-horizon selection, with no countable product measure. -/

variable {α β : Type} {Ω : Finset α} {M k l L N : ℕ} {P Q : α → Prop}

def failure (Ω : Finset α) (P : α → Prop) := Ω.filter (fun x => ¬P x)
def Risk (Ω : Finset α) (M : ℕ) (P : α → Prop) : Prop :=
  (failure Ω P).card * M ≤ Ω.card

lemma mem_failure {x : α} : x ∈ failure Ω P ↔ x ∈ Ω ∧ ¬P x := mem_filter

lemma Risk.mono (h : Risk Ω M P) (h' : ∀ x ∈ Ω, P x → Q x) : Risk Ω M Q := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) h
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun hp => hh (h' x hx hp)⟩

lemma Risk.sure (h : ∀ x ∈ Ω, P x) : Risk Ω M P := by
  have he : Ω.filter (fun x => ¬P x) = ∅ := by
    exact eq_empty_of_forall_notMem fun x hx =>
      (mem_filter.mp hx).2 (h x (mem_filter.mp hx).1)
  simp [Risk,failure,he]

lemma Risk.markov {f : α → ℕ} {T : ℕ} (ht : 0 < T)
    (h : (∑ x ∈ Ω, f x)*M ≤ T*Ω.card) (hp : ∀ x ∈ Ω, f x ≤ T → P x) :
    Risk Ω M P := by
  let S := Ω.filter (fun x => ¬P x)
  have he : T*S.card ≤ ∑ x ∈ Ω, f x := by
    calc
      _ = ∑ _x ∈ S, T := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, f x := sum_le_sum fun x hx => by
        obtain ⟨hx,hh⟩ := mem_filter.mp hx
        exact (lt_of_not_ge (fun he => hh (hp x hx he))).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ he).trans h

lemma Risk.and (h : Risk Ω (2*M) P) (j : Risk Ω (2*M) Q) :
    Risk Ω M (fun x => P x ∧ Q x) := by
  have sub : failure Ω (fun x => P x ∧ Q x) ⊆
      failure Ω P ∪ failure Ω Q := by
    intro x hx
    simp only [failure,mem_filter,mem_union] at hx ⊢
    tauto
  unfold Risk
  apply le_trans (Nat.mul_le_mul_right M (card_le_card sub))
  apply le_trans (Nat.mul_le_mul_right _ (card_union_le _ _))
  unfold Risk at h j
  rw [mul_left_comm] at h j
  rw [add_mul]
  omega

lemma Risk.shrink (h : Risk Ω M P) (hm : k ≤ M) : Risk Ω k P :=
  (Nat.mul_le_mul_left _ hm).trans h

lemma Risk.all {S : Finset β} {F : β → α → Prop}
    (m : ℕ) (hm : 0 < m) (hs : S.card ≤ m)
    (h : ∀ i ∈ S, Risk Ω (m*M) (F i)) : Risk Ω M (fun x => ∀ i ∈ S, F i x) := by
  let B := fun i => failure Ω (F i)
  have he : failure Ω (fun x => ∀ i ∈ S, F i x) ⊆ S.biUnion B := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_failure.mp hx
    push Not at hh
    obtain ⟨i,hi,hx'⟩ := hh
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hx'⟩⟩
  unfold Risk
  apply le_trans (Nat.mul_le_mul_right M ((card_le_card he).trans card_biUnion_le))
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc m, mul_comm m, mul_assoc,Finset.sum_mul]
  calc
    _ ≤ ∑ _i ∈ S, Ω.card := sum_le_sum h
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hs

lemma geometric {f : ℕ → ℕ} (hm : 0 < M) (hL : L ≤ N+1)
    (h : ∀ k ≥ L, k ≤ N → f k * 2^k ≤ M) :
    (∑ k ∈ Ico L (N+1), f k)*2^L < 2*M := by
  induction hL using Nat.decreasingInduction with
  | self => simp; omega
  | of_succ k hk ih =>
    specialize ih fun i hi hu => h i (by omega) hu
    have he : Ico k (N+1) = insert k (Ico (k+1) (N+1)) := by ext i; simp; omega
    rw [he,sum_insert (by simp),add_mul]
    rw [pow_succ,← mul_assoc] at ih
    have := h k le_rfl (by omega)
    omega

lemma lottery {F : ℕ → ℕ → α → Prop} (hΩ : Ω.Nonempty) (hL : 1 ≤ L)
    (h : ∀ k ≥ L, k ≤ N → ∀ l ∈ Ico L k, Risk Ω (2^(2*k)) (F k l)) :
    ∃ x ∈ Ω, ∀ k ≥ L, k ≤ N → ∀ l ∈ Ico L k, F k l x := by
  let B := fun k => failure Ω (fun x => ∀ l ∈ Ico L k, F k l x)
  have he : ∀ k ≥ 1, k ≤ N → (B k).card*2^k ≤ Ω.card := by
    intro k _ hk
    by_cases hl : L ≤ k
    · change Risk Ω (2^k) (fun x => ∀ l ∈ Ico L k, F k l x)
      apply Risk.all (F := F k) (2^k) (by positivity)
      · rw [Nat.card_Ico]
        exact le_trans (Nat.sub_le _ _) (Nat.lt_two_pow_self).le
      · intro l hh
        simpa [two_mul,pow_add] using h k hl hk l hh
    · have h₀ : Ico L k = ∅ := Ico_eq_empty_of_le (by omega)
      simp only [B,failure,h₀]; simp
  have hs : ((Ico 1 (N+1)).biUnion B).card < Ω.card := by
    apply lt_of_le_of_lt card_biUnion_le
    have := geometric (f := fun k => (B k).card) (card_pos.mpr hΩ) (by omega) he
    rw [pow_one] at this
    omega
  obtain ⟨x,hx,hh⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨x,hx,fun k hk hn => ?_⟩
  by_contra hb
  exact hh (mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨by omega,by omega⟩,mem_failure.mpr ⟨hx,hb⟩⟩)

end Erdos749.Cascade
