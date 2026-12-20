import Erdos749.ExposureDraw

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Sampling without replacement. We keep unnormalized sums until the
last step, so empty size slices require no conditional probabilities. -/

variable {S A F : Bits} {r j : ℕ}

def C (n k : ℕ) : ℝ := n.choose k
def share (m r j : ℕ) : ℝ := fall j r / fall j m

lemma C_pos {m r : ℕ} (h : r ≤ m) : 0 < C m r := by
  unfold C
  exact_mod_cast Nat.choose_pos h

lemma C_card (S : Bits) (r) : ((powersetCard r S).card:ℝ) = C S.card r := by
  rw [card_powersetCard]; rfl

lemma fall_C (m r) : fall r m = (r.factorial:ℝ)*C m r := by
  simp [fall,C,Nat.descFactorial_eq_factorial_mul_choose]

lemma share_C {m r j : ℕ} (hj : j ≤ m) :
    C m r * share m r j = if j ≤ r then C (m-j) (r-j) else 0 := by
  rw [share,fall_C,fall_C]
  have hc := C_pos hj
  have hf : 0 < (j.factorial:ℝ) := by positivity
  split_ifs with h
  · have hh : C m r * C r j = C m j * C (m-j) (r-j) := by
      unfold C
      exact_mod_cast Nat.choose_mul h
    field_simp
    linarith only [hh]
  · have hz : C r j = 0 := by simp [C,Nat.choose_eq_zero_of_lt (by omega : r < j)]
    simp [hz]

lemma supersets (ha : A ⊆ S) (hr : A.card ≤ r) :
    ((powersetCard r S).filter (A ⊆ ·)).card = (S.card-A.card).choose (r-A.card) := by
  rw [← card_sdiff_of_subset ha,← card_powersetCard]
  refine card_bij' (fun G _ => G \ A) (fun U _ => U ∪ A) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hg,h⟩ := mem_filter.mp hg
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hg
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ hs,by rw [card_sdiff_of_subset h,he]⟩
  · intro U hu
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
    have hd := Disjoint.mono_left hs disjoint_sdiff.symm
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hs.trans sdiff_subset) ha,
      by rw [card_union_of_disjoint hd,he]; omega⟩,subset_union_right⟩
  · exact fun _ h => sdiff_union_of_subset (mem_filter.mp h).2
  · exact fun _ h => union_sdiff_cancel_right
      (Disjoint.mono_left (mem_powersetCard.mp h).1 disjoint_sdiff.symm)

lemma query_sum (ha : A ⊆ S) (r) :
    ∑ G ∈ powersetCard r S, query A G = C S.card r * share S.card r A.card := by
  rw [share_C (card_le_card ha)]
  unfold query
  rw [sum_boole]
  split_ifs with h
  · rw [supersets ha h]; rfl
  · have he : (powersetCard r S).filter (A ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun _ hg hs => h ((card_le_card hs).trans_eq (mem_powersetCard.mp hg).2)
    simp [he]

lemma intersection_sum (hf : F ⊆ S) (r j) :
    ∑ G ∈ powersetCard r S, fall j (F ∩ G).card =
      C S.card r * (fall j F.card * share S.card r j) := by
  calc
    _ = (j.factorial:ℝ) * ∑ A ∈ powersetCard j F, ∑ G ∈ powersetCard r S, query A G := by
      rw [sum_comm,Finset.mul_sum]
      refine sum_congr rfl fun G _ => ?_
      rw [Marked.fall_eq (inter_subset_left (s₂ := G))]
      congr 1
      refine sum_congr rfl fun A ha => ?_
      have hs := (mem_powersetCard.mp ha).1
      have he : A ⊆ F ∩ G ↔ A ⊆ G :=
        ⟨fun h => h.trans inter_subset_right,fun h => subset_inter hs h⟩
      simp only [Marked.test,query,he]
    _ = _ := by
      have hh (A) (ha : A ∈ powersetCard j F) :
          ∑ G ∈ powersetCard r S, query A G = C S.card r * share S.card r j := by
        obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
        rw [query_sum (hs.trans hf),he]
      rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,C_card,fall_C]
      ring

end Erdos749.Moment.Exposure
