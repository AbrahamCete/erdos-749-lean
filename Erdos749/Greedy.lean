import Erdos749.Ways

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets

/-!
Greedily choose a different horizontal offset for each new layer.
The cumulative deficit (over any number of layers) is O(Q).
-/

def hits (Q : ℕ) (T R : Finset ℕ) (w : ℕ) :=
  R.filter (fun r => ∃ z ∈ T, z + w = 2*Q+r)

lemma count_hits {Q : ℕ} {T R : Finset ℕ} (ht : T ⊆ range (2*Q)) (hr : R ⊆ range Q) :
    ∑ w ∈ range (3*Q), (hits Q T R w).card = R.card * T.card := by
  simp only [hits, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ R, T.card := by
      refine sum_congr rfl fun r h => ?_
      have hl := mem_range.mp (hr h)
      rw [← card_filter]
      let f := fun z => 2*Q + r - z
      have hh : (range (3*Q)).filter (fun w => ∃ z ∈ T, z+w = 2*Q+r) = T.image f := by
        ext w
        rw [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨_,z,hz,he⟩
          exact ⟨z,hz, by unfold f; omega⟩
        · rintro ⟨z,hz,rfl⟩
          have := mem_range.mp (ht hz)
          exact ⟨by unfold f; omega,z,hz, by unfold f; omega⟩
      rw [hh]
      apply card_image_of_injOn
      intro z hz y hy he
      have := mem_range.mp (ht hz)
      have := mem_range.mp (ht hy)
      unfold f at he
      omega
    _ = _ := by simp

lemma good_offset {Q : ℕ} {T R : Finset ℕ} (hp : 0 < Q) (ht : T ⊆ range (2*Q))
    (hr : R ⊆ range Q) :
    ∃ w < 3*Q, R.card * T.card ≤ 3*Q * (hits Q T R w).card := by
  have hh : ∑ _ ∈ range (3*Q), R.card*T.card ≤ ∑ w ∈ range (3*Q), 3*Q * (hits Q T R w).card := by
    rw [sum_const, card_range, smul_eq_mul, ← Finset.mul_sum, count_hits ht hr]
  obtain ⟨w,hw,he⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity)) hh
  exact ⟨w,mem_range.mp hw,he⟩

def pick (Q : ℕ) (T R : Finset ℕ) :=
  if h : ∃ w < 3*Q, R.card * T.card ≤ 3*Q * (hits Q T R w).card then h.choose else 0

def residual (Q : ℕ) (T : Finset ℕ) : ℕ → Finset ℕ
  | 0 => range Q
  | j+1 => let R := residual Q T j; R \ hits Q T R (pick Q T R)

def offset (Q : ℕ) (T : Finset ℕ) (j : ℕ) := pick Q T (residual Q T j)

lemma residual_sub (Q : ℕ) (T : Finset ℕ) (j : ℕ) : residual Q T j ⊆ range Q := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    rw [residual]
    exact Subset.trans sdiff_subset ih

lemma offset_spec {Q b : ℕ} {T : Finset ℕ} (hp : 0 < Q) (ht : T ⊆ range (2*Q))
    (hd : Q ≤ b*T.card) (j : ℕ) :
    offset Q T j < 3*Q ∧ 3*b * (residual Q T (j+1)).card ≤ (3*b-1) * (residual Q T j).card := by
  let R := residual Q T j
  have hh := good_offset hp ht (residual_sub Q T j)
  have he : pick Q T R = hh.choose := by
    unfold pick R
    rw [dite_eq_left hh]
  have hw : offset Q T j < 3*Q ∧ R.card * T.card ≤ 3*Q * (hits Q T R (offset Q T j)).card := by
    unfold offset
    rw [he]
    exact hh.choose_spec
  refine ⟨hw.1,?_⟩
  have hs : hits Q T R (offset Q T j) ⊆ R := filter_subset _ _
  have he' : R.card ≤ 3*b*(hits Q T R (offset Q T j)).card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ b*(R.card*T.card) := by nlinarith only [Nat.mul_le_mul_right R.card hd]
      _ ≤ _ := by linarith only [Nat.mul_le_mul_left b hw.2]
  change 3*b * (R \ hits Q T R (offset Q T j)).card ≤ (3*b-1) * R.card
  rw [card_sdiff_of_subset hs]
  have hb : 0 < b := Nat.pos_of_mul_pos_right (hp.trans_le hd)
  have he'' := Nat.sub_add_cancel (show 1 ≤ 3*b by omega)
  have hh' := Nat.mul_le_mul_left (3*b) (card_le_card hs)
  rw [Nat.mul_sub]
  have h : (3*b-1)*R.card + R.card = 3*b*R.card := by
    conv_lhs => rhs; rw [← one_mul R.card]
    rw [← add_mul, he'']
  omega

theorem cumulative_residual {Q b : ℕ} {T : Finset ℕ} (hp : 0 < Q) (ht : T ⊆ range (2*Q))
    (hd : Q ≤ b*T.card) (K : ℕ) :
    (∑ j ∈ range K, (residual Q T (j+1)).card) + (3*b-1) * (residual Q T K).card ≤ (3*b-1)*Q := by
  induction K with
  | zero => simp [residual]
  | succ K ih =>
    rw [sum_range_succ]
    have hb : 0 < b := Nat.pos_of_mul_pos_right (hp.trans_le hd)
    have he := Nat.sub_add_cancel (show 1 ≤ 3*b by omega)
    have h := (offset_spec hp ht hd K).2
    have hu := congrArg (· * (residual Q T (K+1)).card) he
    rw [add_mul,one_mul] at hu
    omega

theorem covered_by {Q r : ℕ} {T : Finset ℕ} (hr : r < Q) {L : ℕ}
    (h : r ∉ residual Q T L) :
    ∃ j < L, ∃ z ∈ T, z + offset Q T j = 2*Q+r := by
  induction L with
  | zero => exact (h (mem_range.mpr hr)).elim
  | succ j ih =>
    by_cases hr' : r ∈ residual Q T j
    · refine ⟨j,by omega,?_⟩
      rw [residual, mem_sdiff] at h
      exact (mem_filter.mp (of_not_not fun hn => h ⟨hr',hn⟩)).2
    · obtain ⟨i,hi,he⟩ := ih hr'
      exact ⟨i,by omega,he⟩

end Erdos749.Packets
