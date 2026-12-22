import Erdos749.FaultDebit

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ} {R : Lists}

lemma debit_mono (A B : Set ℕ) (h : M ≤ N) : Grove.debit A B M ≤ Grove.debit A B N := by
  have hh (S : Set ℕ) : (box S M).card ≤ (box S N).card :=
    card_le_card (filter_subset_filter _ (range_mono h))
  exact Nat.mul_le_mul (hh _) (hh _)

theorem debit_small (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R) (q : ℕ) :
    ∀ᶠ N in atTop, q*Grove.debit A (remain A R) N ≤ N := by
  let k := (C+5)*(C+1)
  let m := 2*2^depth C+4*q*k*constant C
  filter_upwards [eventually_ge_atTop (4^m)] with N hN
  let j := Nat.log 4 N
  have hj : m ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 4^j ≤ N := Nat.pow_log_le_self _ hp.ne'
  have hu : N ≤ 4^(j+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hx : 4*q*k ≤ (j+1)/constant C :=
    (Nat.le_div_iff_mul_le (by unfold constant;positivity)).mpr (by unfold m at hj;omega)
  have he : 4*q*k ≤ 2^((j+1)/constant C) := hx.trans Nat.lt_two_pow_self.le
  have hh : 2*2^depth C ≤ j+1 := by unfold m at hj;omega
  have hz : 4*q*k*Grove.debit A (remain A R) N ≤ k*4^(j+1) :=
    (Nat.mul_le_mul he (debit_mono _ _ hu)).trans (debit hc hr hh)
  have hk : 0 < 4*k := by unfold k;positivity
  apply le_trans _ hl
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = 4*q*k*Grove.debit A (remain A R) N := by ring
    _ ≤ k*4^(j+1) := hz
    _ = _ := by ring

lemma debit_real (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, (Grove.debit A (remain A R) N:ℝ) ≤ ε*N := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
  have h₁ := (div_lt_iff₀ he).mp hq
  filter_upwards [debit_small hc hr q] with N hn
  have hh := (Nat.cast_le (α:=ℝ)).mpr hn
  rw [Nat.cast_mul] at hh
  exact le_trans (le_of_eq (one_mul _).symm)
    ((mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg _)).trans
      (by rw [mul_comm (q:ℝ),mul_assoc];exact mul_le_mul_of_nonneg_left hh he.le))

/-- The deletion changes the sumset by a set of natural density zero.
In particular its ordinary lower density is unchanged. -/
theorem prune (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R) :
    (remain A R + remain A R).lowerDensity = (A+A).lowerDensity := by
  have hs : remain A R ⊆ A := fun _ h => h.1
  refine le_antisymm (Torrent.density_mono (Set.add_subset_add hs hs)) ?_
  apply le_of_forall_lt_imp_le_of_dense
  intro d hd
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  have hh : ∀ᶠ N in atTop, b < (A+A).partialDensity Set.univ N :=
    eventually_lt_of_lt_liminf hb' (isBoundedUnder_of_eventually_ge
      (a:=0) (Eventually.of_forall fun _ => by rw [partial_eq,preCount];positivity))
  apply lower_from_partial
  filter_upwards [hh,debit_real hc hr (sub_pos.mpr hb),eventually_gt_atTop 0] with N hu he hp
  have hm := (Nat.cast_le (α:=ℝ)).mpr (Grove.missing_le A (remain A R) N)
  rw [Nat.cast_add] at hm
  rw [partial_eq,lt_div_iff₀ (by positivity : 0 < (N:ℝ))] at hu
  rw [partial_eq,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  linarith only [hm,he,hu,FiniteTest.complement (A+A) N,
    FiniteTest.complement (remain A R+remain A R) N]

end Erdos749.Fault
