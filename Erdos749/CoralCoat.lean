import Erdos749.CoralDocks

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- An elementary integral covering estimate; there is no divisibility
condition on the group size or on the number of colours. -/
lemma cross (X Y : Finset G) :
    ∃ t : G, X.card * Y.card ≤ Fintype.card G * #(X.filter (fun x => x-t ∈ Y)) := by
  let f (t : G) := X.filter (fun x => x-t ∈ Y)
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => (f t).card) univ_nonempty
  have he (x : G) : #{t : G | x-t ∈ Y} = Y.card := by
    exact card_bij' (fun t _ => x-t) (fun u _ => x-u)
      (fun t h => (mem_filter.mp h).2) (fun u h => mem_filter.mpr ⟨mem_univ _,by simpa⟩)
      (by intros;simp) (by intros;simp)
  have hh : ∑ t, (f t).card = X.card * Y.card := by
    unfold f
    have ct (t : G) : #(X.filter fun x => x-t ∈ Y) = ∑ x ∈ X, if x-t ∈ Y then 1 else 0 :=
      by simp
    simp_rw [ct]
    rw [sum_comm]
    simp_rw [Finset.sum_boole,he]
    simp
  refine ⟨t,?_⟩
  rw [← hh]
  simpa using sum_le_card_nsmul univ (fun t => (f t).card) _ ht

def openSet (Y U : Finset G) := univ \ (Y + U)

lemma after (Y U : Finset G) (z : G) : openSet Y (insert z U) ⊆
    openSet Y U \ ((openSet Y U).filter (fun x => x-z ∈ Y)) := by
    intro x hx
    have H := (mem_sdiff.mp hx).2
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h =>
      H (Finset.add_subset_add_left (subset_insert z U) h)⟩,
      fun h => H (mem_add.mpr ⟨x-z,(mem_filter.mp h).2,z,mem_insert_self ..,sub_add_cancel ..⟩)⟩

lemma grow {Y : Finset G} (h : Fintype.card G ≤ Y.card * k) (U : Finset G) :
    ∃ z, (openSet Y (insert z U)).card * (k+1) ≤ (openSet Y U).card * k := by
  let X := openSet Y U
  obtain ⟨z,hz⟩ := cross X Y
  let C := X.filter (fun x => x-z ∈ Y)
  have hh : X.card ≤ C.card*k := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans (by
      rw [mul_comm _ X.card,← mul_assoc]
      exact Nat.mul_le_mul_right _ hz)
  have hs : openSet Y (insert z U) ⊆ X \ C := after Y U z
  have he := card_sdiff_add_card_eq_card (show C ⊆ X from filter_subset ..)
  refine ⟨z,(Nat.mul_le_mul_right _ (card_le_card hs)).trans ?_⟩
  change _ ≤ X.card*k
  conv_rhs => rw [← he,add_mul]
  rw [Nat.mul_succ]
  omega

lemma multiply {Y : Finset G} (h : Fintype.card G ≤ Y.card*k)
    (U : Finset G) (j : ℕ) :
    ∃ T : Finset G, U ⊆ T ∧ T.card ≤ U.card+j ∧
      (openSet Y T).card * (k+j) ≤ (openSet Y U).card * k := by
  induction j with
  | zero => exact ⟨U,subset_rfl,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨T,ht,hc,hT⟩ := ih
    obtain ⟨z,hz⟩ := grow h T
    have hk : 0 < k := Nat.pos_of_dvd_of_pos (dvd_mul_left ..)
      (lt_of_lt_of_le Fintype.card_pos h)
    refine ⟨insert z T,ht.trans (subset_insert ..),
      (card_insert_le ..).trans (Nat.succ_le_succ hc),?_⟩
    have hl := Nat.mul_le_mul_right (k+j) hz
    apply Nat.le_of_mul_le_mul_right _ hk
    refine le_trans ?_ (Nat.mul_le_mul_right k hT)
    exact le_trans (b := (openSet Y (insert z T)).card * (k+1)*(k+j))
      (by nlinarith) (hl.trans_eq (by ring))

lemma halve {Y : Finset G} (h : Fintype.card G ≤ Y.card*k) (U : Finset G) :
    ∃ T : Finset G, U ⊆ T ∧ T.card ≤ U.card+k ∧
      2 * (openSet Y T).card ≤ (openSet Y U).card := by
  obtain ⟨T,ht,hc,hT⟩ := multiply h U k
  have hk : 0 < k := Nat.pos_of_dvd_of_pos (dvd_mul_left ..)
    (lt_of_lt_of_le Fintype.card_pos h)
  refine ⟨T,ht,hc,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hk
  exact le_trans (le_of_eq (by ring)) hT

/-- After a first coating the multiplicative boost per remaining
translate is the reciprocal of the missing fraction. -/
lemma boost {Y : Finset G} (h : k * #(univ \ Y) ≤ Fintype.card G) (U : Finset G) :
    ∃ z, k * (openSet Y (insert z U)).card ≤ (openSet Y U).card := by
  let X := openSet Y U
  obtain ⟨z,hz⟩ := cross X Y
  let C := X.filter (fun x => x-z ∈ Y)
  have hc : #(X \ C) * Fintype.card G ≤ X.card * #(univ \ Y) := by
    have hu := card_sdiff_add_card_eq_card (subset_univ Y)
    rw [card_univ] at hu
    have h' := congrArg (X.card * ·) hu
    rw [mul_add,mul_comm X.card (Fintype.card G)] at h'
    have h'' := congrArg (Fintype.card G * ·)
      (card_sdiff_add_card_eq_card (show C ⊆ X from filter_subset ..))
    rw [mul_add] at h''
    change _ ≤ _ * C.card at hz
    rw [mul_comm];omega
  have hs : openSet Y (insert z U) ⊆ X \ C := after Y U z
  refine ⟨z,(Nat.mul_le_mul_left _ (card_le_card hs)).trans ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := G))
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ hc).trans (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h)

end Erdos749.Coral
