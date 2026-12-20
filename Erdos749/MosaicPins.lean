import Erdos749.MosaicStep

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

variable {X Y S T F D : V} {n i j m R L : ℕ} {a : Coin} {δ σ : ℝ}

lemma pinned (h : Sparse a δ σ) (hl : loss R σ ≤ 1) (ht : T ⊆ range L) (hx : X ⊆ range L)
    (hc : X.card + 8*T.card ≤ R) :
    |E a R (range L) (pin T X) - main a T X| ≤ amt R σ (order T 0) * weight a X := by
  induction T using Finset.induction_on generalizing X with
  | empty =>
    rw [read_empty a hx (by omega)]
    have he : factors a ∅ X = 1 := prod_empty
    rw [main,weight,he,mul_one,sub_self,abs_zero]
    exact mul_nonneg (amt_nonneg R h.size_pos _) (weight_nonneg a X)
  | @insert n T hn ih =>
    have hn' := mem_range.mp (ht (mem_insert_self _ _))
    have ht' : T ⊆ range L := (subset_insert _ _).trans ht
    have H (j) : Trial a R L σ T n j := by
      induction j with
      | zero =>
        intro Y hy hd
        rw [first,ideal_zero]
        exact ih ht' hy (by omega)
      | succ _ hg => exact hg.next h hl hn' hn
    rw [card_insert_of_notMem hn] at hc
    have hw := weight_nonneg a X
    have ha := amt_nonneg R h.size_pos (order T 4)
    have he (j) (hj : j ≤ 4) :
        |E a R (range L) (test T X n j) - ideal a T X n j| ≤ amt R σ (order T 4) * weight a X :=
      (H j X hx (by omega)).trans (mul_le_mul_of_nonneg_right
        (amt_le R h.size_pos (by unfold order;omega)) hw)
    rw [read_add,← exchange a X hn]
    apply (alt_bound (f := fun j => E a R (range L) (test T X n j))
      (g := ideal a T X n) (mul_nonneg ha hw) he).trans
    rw [show order (insert n T) 0 = order T 4 + 1 by
      unfold order;rw [card_insert_of_notMem hn];omega,amt_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg ha hw)

def atom (T D X : V) : M :=
  fun F => if State T X F ∧ Disjoint D F then 1 else 0

lemma atom_step (T D : V) :
    atom T (insert i D) X = atom T D X -
      if stable T X (insert i X) then atom T D (insert i X) else 0 := by
  ext F
  have he : Disjoint (insert i D) F ↔ i ∉ F ∧ Disjoint D F := disjoint_insert_left
  rw [Pi.sub_apply]
  by_cases hh : i ∈ F
  · have hg : State T X F ↔ stable T X (insert i X) ∧ State T (insert i X) F := by
      by_cases hx : X ⊆ F
      · exact sandwich (subset_insert _ _) (insert_subset hh hx)
      have hy : ¬insert i X ⊆ F := fun g => hx ((subset_insert _ _).trans g)
      simp [State,hx,hy]
    simp only [atom,ite_apply,Pi.zero_apply,he,hg,hh]
    split_ifs <;> first | ring1 | tauto
  have hg : ¬State T (insert i X) F := fun h => hh (h.1 (mem_insert_self _ _))
  simp [atom,ite_apply,he,hh,hg]

def charge (R : ℕ) (σ : ℝ) (D : V) := loss R σ + 2*D.card*σ

lemma charge_le (hs : 0 < σ) (hd : D.card ≤ R) : charge R σ D ≤ 3*loss R σ := by
  have hh : (D.card:ℝ) ≤ R := by exact_mod_cast hd
  unfold charge loss
  nlinarith

lemma atom_error (h : Sparse a δ σ) (hl : 3*loss R σ ≤ 1) (ht : T ⊆ range L)
    (hx : X ⊆ range L) (hd : D ⊆ range L) (ha : Disjoint D X)
    (hc : X.card + 8*T.card + D.card ≤ R) :
    |E a R (range L) (atom T D X) - main a T X| ≤
      64 ^ order T 0 * charge R σ D * weight a X := by
  induction D using Finset.induction_on generalizing X with
  | empty =>
    have he : atom T ∅ X = pin T X := by ext; simp [atom,pin]
    rw [he,charge,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact pinned h (by linarith) ht hx (by omega)
  | @insert i D hi ih =>
    obtain ⟨hg,ha⟩ := disjoint_insert_left.mp ha
    have hd' := (subset_insert i D).trans hd
    rw [card_insert_of_notMem hi] at hc
    have hv := ih hx hd' ha (by omega)
    have h₀ : |E a R (range L) (if stable T X (insert i X) then atom T D (insert i X) else 0)| ≤
        2*64^order T 0 * (σ * weight a X) := by
      split
      · have hy := insert_subset (hd (mem_insert_self _ _)) hx
        have hq : Disjoint D (insert i X) := disjoint_insert_right.mpr ⟨hi,ha⟩
        have hh := ih hy hd' hq (by have := card_insert_le i X;omega)
        have hk := (charge_le (D := D) h.size_pos (show D.card ≤ R by omega)).trans hl
        apply (trial_bound hk (weight_nonneg a _) hh (main_bound h _ _)).trans
        have hw : wt a (insert i X) ≤ wt a X * σ := by
          rw [wt,prod_insert hg,mul_comm]
          exact mul_le_mul_of_nonneg_left (h.pointwise i) (wt_pos a X)
        exact mul_le_mul_of_nonneg_left (weight_up (subset_insert _ _) hw) (by positivity)
      · rw [map_zero,abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg h.size_pos.le (weight_nonneg _ _))
    rw [atom_step,map_sub,sub_right_comm]
    apply (abs_sub _ _).trans
    apply (add_le_add hv h₀).trans_eq
    rw [charge,charge,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

end Erdos749.Moment.Mosaic
