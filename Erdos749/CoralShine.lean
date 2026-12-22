import Erdos749.CoralCoat

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def shifts (k t : ℕ) := 1 + (k+2)*t

structure Good (Y : Finset G) (k t : ℕ) (U : Finset G) : Prop where
  start : 0 ∈ U
  size : U.card ≤ shifts k t
  single : 2^t * (openSet Y U).card ≤ Fintype.card G
  double : 2^(t^2) * (openSet (Y+U) U).card ≤ Fintype.card G

lemma Good.step {Y U : Finset G} (h : Fintype.card G ≤ Y.card * k)
    (hu : Good Y k t U) : ∃ T : Finset G, Good Y k (t+1) T ∧ U ⊆ T := by
  obtain ⟨W,hw,hc,hw'⟩ := halve h U
  have hh : 2^(t+1) * (openSet Y W).card ≤ Fintype.card G := by
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hw').trans hu.single
  obtain ⟨z,hz⟩ := boost (Y := Y+W) hh W
  obtain ⟨v,hv⟩ := boost (Y := Y+W) hh (insert z W)
  let T := insert v (insert z W)
  have he : W ⊆ T := (subset_insert ..).trans (subset_insert ..)
  refine ⟨T,⟨he (hw hu.start),?_,?_,?_⟩,hw.trans he⟩
  · have hs := hu.size
    have ht := card_insert_le v (insert z W)
    have h' := card_insert_le z W
    unfold shifts at hs ⊢
    rw [Nat.mul_succ]
    unfold T
    omega
  · exact (Nat.mul_le_mul_left _ (card_le_card
      (sdiff_subset_sdiff subset_rfl (Finset.add_subset_add_left he)))).trans hh
  · have hl : (openSet (Y+T) T).card ≤ (openSet (Y+W) T).card :=
      card_le_card (sdiff_subset_sdiff subset_rfl
        (Finset.add_subset_add_right (Finset.add_subset_add_left he)))
    have hr : (openSet (Y+W) W).card ≤ (openSet (Y+U) U).card :=
      card_le_card (sdiff_subset_sdiff subset_rfl
        (Finset.add_subset_add (Finset.add_subset_add_left hw) hw))
    refine le_trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show (t+1)^2 ≤ t^2+(t+1)+(t+1) by nlinarith)) hl) ?_
    rw [pow_add,pow_add,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ (((Nat.mul_le_mul_left _ hv).trans hz).trans hr)).trans hu.double

/-- A single nested multiscale covering: linear translate budget,
squared exponent in the double-sum deficiency. -/
theorem shine {Y : Finset G} (h : Fintype.card G ≤ Y.card * k) :
    ∃ U : ℕ → Finset G, Monotone U ∧ ∀ t, Good Y k t (U t) := by
  have hb : Good Y k 0 {0} := ⟨by simp,by simp [shifts],
    by simpa using card_le_univ (openSet Y {0}),
    by simpa using card_le_univ (openSet (Y+{0}) {0})⟩
  let f : (t : ℕ) → {U : Finset G // Good Y k t U} := Nat.rec ⟨{0},hb⟩
    (fun _ u => ⟨(Good.step h u.property).choose,(Good.step h u.property).choose_spec.1⟩)
  exact ⟨fun t => (f t).val,monotone_nat_of_le_succ (fun t =>
    (Good.step h (f t).property).choose_spec.2),fun t => (f t).property⟩

end Erdos749.Coral
