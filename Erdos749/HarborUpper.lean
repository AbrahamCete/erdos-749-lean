import Erdos749.HarborRange

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}
variable {F : State} {η : ℝ}

def leftPairs (F : State) (n t : ℕ) :=
  (antidiagonal t).filter fun z =>
    z.1 ∈ shell (F n) ∧ (z.2 ∈ shell (F n) ∨ z.2 ∈ before F n)

def price (F : State) (n : ℕ) (u : Word n) :=
  mixed (F n) (F n) u + mixed (F n) (history F n) u

lemma left_card (F : State) (n t : ℕ) :
    (leftPairs F n t).card ≤ price F n t * 17 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (mixed_union (F n) (F n) (history F n) t))
  unfold mixed
  apply by_residue (leftPairs F n t) Prod.fst
  · intro p hp q hq he
    have h₁ := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hp).1
    have h₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hq).1
    exact Prod.ext he (by omega)
  · intro z hz
    exact (mem_shell.mp (mem_filter.mp hz).2.1).1.2
  · intro z hz
    obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp hz
    refine mem_meet.mpr ⟨(mem_shell.mp h₁).2,?_⟩
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp ht, Nat.cast_add, add_sub_cancel_left]
    simp only [mem_union]
    exact (h₂.imp (fun h => (mem_shell.mp h).2)
      (fun h => mem_history.mpr ⟨_,h,rfl⟩))

def window (t : ℕ) := Icc (Nat.log 4 t - 3) (Nat.log 4 t)

lemma window_card (t : ℕ) : (window t).card ≤ 4 := by rw [window, Nat.card_Icc]; omega

lemma left_exists {z : ℕ × ℕ} (ht : z.1+z.2 = t)
    (hx : z.1 ∈ shell (F n)) (hy : z.2 ∈ shell (F l)) (hn : l ≤ n) :
    ∃ i ∈ window t, z ∈ leftPairs F i t := by
  obtain ⟨h₁,h₂⟩ := (mem_shell.mp hx).1
  have h₃ := (mem_shell.mp hy).1.2
  have hle := Nat.pow_le_pow_right (by decide : 0 < 4) hn
  have hlt : t < 4^(n+3) := by rw [pow_add]; omega
  have htk : 4^n ≤ t := by omega
  have hp := lt_of_lt_of_le (by positivity : 0 < 4^n) htk
  have hu := Nat.log_lt_of_lt_pow hp.ne' hlt
  have hl := Nat.le_log_of_pow_le (by decide) htk
  refine ⟨n, mem_Icc.mpr ⟨by omega, hl⟩,
    mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ht, hx, ?_⟩⟩
  rcases hn.eq_or_lt with rfl|h
  · exact Or.inl hy
  exact Or.inr (mem_before.mpr ⟨_,h,hy⟩)

lemma global_charge (F : State) (t : ℕ) :
    sumRep (pile F) t ≤ 2 * ∑ i ∈ window t, price F i t * 17 := by
  let L := (window t).biUnion fun i => leftPairs F i t
  have hL : L.card ≤ ∑ i ∈ window t, price F i t * 17 :=
    (card_biUnion_le ..).trans (sum_le_sum fun i _ => left_card F i t)
  rw [sumRep_def, two_mul]
  refine le_trans ?_ (Nat.add_le_add hL (card_image_le (f := Prod.swap) |>.trans hL))
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨ht,⟨n,hx⟩,⟨l,hy⟩⟩ := mem_filter.mp hz
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rcases le_total l n with h|h
  · exact mem_union_left _ (mem_biUnion.mpr (left_exists hh hx hy h))
  · have hs : z.swap.1+z.swap.2 = t := (add_comm _ _).trans hh
    exact mem_union_right _ (mem_image.mpr
      ⟨z.swap,mem_biUnion.mpr (left_exists hs hy hx h),rfl⟩)

lemma charge_bound {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i ∈ window t, (price F i t : ℝ) ≤ B) :
    (sumRep (pile F) t : ℝ) ≤ 136 * B := by
  have hw : ((window t).card : ℝ) ≤ 4 := by exact_mod_cast window_card t
  apply (Nat.cast_le.mpr (global_charge F t)).trans
  push_cast
  have hh := sum_le_sum (s := window t) (fun i hi =>
    mul_le_mul_of_nonneg_right (h i hi) (by norm_num : (0:ℝ) ≤ 17))
  rw [sum_const, nsmul_eq_mul] at hh
  nlinarith

end Erdos749.Harbor
