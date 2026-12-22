import Erdos749.ScreeTolls

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

def ratio (F : Finset ℕ) (p : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((F.card:ℝ)/(F.image p).card-1)/2^i

def pressure (F : Finset ℕ) (p : ℕ → ℕ) (i : ℕ) : ℝ :=
  max 0 (ratio F p i - 2*2^i/(F.card:ℝ))

variable {p₀ : ℕ → ℕ} {Y : ℕ → Finset ℕ} {I : Finset ℕ}

lemma ratio_nn (hf : F.Nonempty) (p : ℕ → ℕ) (i : ℕ) : 0 ≤ ratio F p i := by
  have hp : (0:ℝ) < (F.image p).card := by exact_mod_cast card_pos.mpr (hf.image _)
  exact div_nonneg (sub_nonneg.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr card_image_le)))
    (by positivity)

lemma receipt (hf : F.Nonempty) (hs : Stencil F p₀ (Y i)) :
    F.card * ratio F p₀ i ≤ 2 * bill Y (load F) i := by
  have hh : (F.card:ℝ)^2 ≤ (F.image p₀).card *
      ((F.card:ℝ) + 2 * ∑ d ∈ Y i, load F d) := by
    unfold load
    exact_mod_cast (pairs_lower F p₀).trans (Nat.mul_le_mul_left _ (pairs_upper hs))
  have hp : (0:ℝ) < (F.image p₀).card := by exact_mod_cast card_pos.mpr (hf.image _)
  unfold ratio bill
  field_simp
  linarith

lemma credit (hf : F.Nonempty) (hs : Stencil F p₀ (Y i)) (hy : (Y i).card ≤ 4^i) :
    F.card * pressure F p₀ i ≤ 2 * bill Y (skip F) i := by
  have hF : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hf
  unfold pressure
  rw [mul_max_of_nonneg _ _ hF.le,max_le_iff]
  constructor
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (sum_nonneg fun _ _ => le_max_left ..) (by positivity))
  rw [mul_sub,mul_div_cancel₀ _ hF.ne']
  have hh : bill Y (load F) i ≤ bill Y (skip F) i + 2^i := by
    unfold bill
    have hu := sum_le_sum (s:=Y i) fun x _ =>
      (show load F x ≤ skip F x + 1 from sub_le_iff_le_add.mp (le_max_right ..))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hu
    have hx : ((Y i).card:ℝ) ≤ 2^i*2^i := by
      rw [← sq,← pow_mul,mul_comm i,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
      exact_mod_cast hy
    field_simp
    linarith
  linarith only [receipt hf hs,hh]

def Family (F : Finset ℕ) (I : Finset ℕ) (p : ℕ → ℕ → ℕ) :=
  ∀ i ∈ I, ∃ S, Stencil F (p i) S ∧ S.card ≤ 4^i

variable {P : ℕ → ℕ → ℕ}

lemma Family.select (hp : Family F I P) :
    ∃ Y : ℕ → Finset ℕ, ∀ i ∈ I, Stencil F (P i) (Y i) ∧ (Y i).card ≤ 4^i := by
  choose! Y hY using hp
  exact ⟨Y,hY⟩

theorem ledger (hf : F.Nonempty) (hc : height F ≤ C) (hp : Family F I P) :
    ∑ i ∈ I, ratio F (P i) i ^ 2 ≤ 6 * ((C-1:ℕ):ℝ) := by
  have hF : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hf
  obtain ⟨Y,hY⟩ := hp.select
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < F.card^2 by positivity)
  have he := price (I:=I) (Y:=Y) (fun i hi => (hY i hi).2) (f:=load F)
    (fun _ => Nat.cast_nonneg _)
  have hx : (F.card:ℝ)^2 * (∑ i ∈ I, ratio F (P i) i ^ 2) ≤
      4 * ∑ i ∈ I, bill Y (load F) i ^ 2 := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_pow,show (4:ℝ)=2^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hF.le (ratio_nn hf ..)) (receipt hf (hY i hi).1) _
  linarith only [he,hx,diagonal hc (I.biUnion Y)]

theorem discounted (hf : F.Nonempty) (hc : height F ≤ C) (hp : Family F I P) :
    ∑ i ∈ I, pressure F (P i) i ^ 2 ≤ 6 * (((C-2:ℕ):ℝ) + 1/F.card) := by
  have hF : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hf
  obtain ⟨Y,hY⟩ := hp.select
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < F.card^2 by positivity)
  have he := tolls hc (I:=I) (Y:=Y) (fun i hi => (hY i hi).2)
  have hx : (F.card:ℝ)^2 * (∑ i ∈ I, pressure F (P i) i ^ 2) ≤
      4 * ∑ i ∈ I, bill Y (skip F) i ^ 2 := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_pow,show (4:ℝ)=2^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hF.le (le_max_left ..))
      (credit hf (hY i hi).1 (hY i hi).2) _
  have hid : (F.card:ℝ)^2 * (6 * (((C-2:ℕ):ℝ) + 1/F.card)) =
      6 * (((C-2:ℕ):ℝ) * (F.card:ℝ)^2 + F.card) := by field_simp
  rw [hid]
  linarith only [he,hx]

end Erdos749.Scree
