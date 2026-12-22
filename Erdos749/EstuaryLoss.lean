import Erdos749.EstuaryThin

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ} {w w' : ℕ → ℕ}
open Shoal (attic Roof)

lemma miss_batch (S : Set ℕ) {W : Finset (Word n)} (hM : u ≤ l + M*4^n)
    (h : ∀ t, l ≤ t → t < u → t ∉ S → (t : Word n) ∈ W) :
    miss S u ≤ miss S l + M*W.card := by
  let R := (Ico l u).filter fun t => t ∉ S
  have hh : R.card ≤ M*W.card := by
    rw [← card_range M,← card_product]
    refine card_le_card_of_injOn (fun t => ((t-l)/4^n,(t:Word n))) ?_ ?_
    · intro t ht
      obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp ht).1
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by omega)),h t hl hu (mem_filter.mp ht).2⟩
    intro x hx y hy he
    have h₁ := (mem_Ico.mp (mem_filter.mp hx).1).1
    have h₂ := (mem_Ico.mp (mem_filter.mp hy).1).1
    have hq : (x-l)/4^n = (y-l)/4^n := (Prod.mk.inj he).1
    have hr : (x-l)%4^n = (y-l)%4^n :=
      (ZMod.natCast_eq_natCast_iff (x-l) (y-l) (4^n)).mp
        (by rw [Nat.cast_sub h₁,Nat.cast_sub h₂,(Prod.mk.inj he).2])
    have he' := Nat.mod_add_div (x-l) (4^n)
    rw [hr,hq,Nat.mod_add_div] at he'
    omega
  refine le_trans (card_le_card ?_) ((card_union_le _ R).trans (Nat.add_le_add_left hh _))
  intro t ht
  obtain ⟨ht,hs⟩ := mem_filter.mp ht
  rcases lt_or_ge t l with hl|hl
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hl,hs⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,mem_range.mp ht⟩,hs⟩)

/-- Each scale admits one period of exceptional residues. No independence
between different periods or between different scales is required. -/
def Periodic (S : Set ℕ) (η : ℝ) (j : ℕ) :=
  ∃ n ≤ j, ∃ W : Finset (Word n), (W.card:ℝ) ≤ η*4^n ∧
    ∀ t : ℕ, 3*4^j ≤ t → t < 3*4^(j+1) → t ∉ S → (t:Word n) ∈ W

theorem periods (ha : Roof K A) (hf : Coherent A K C L b₀ B F)
    (hk : 1 ≤ k) (hw : ∀ᶠ n in atTop, k ≤ w n) :
    ∀ᶠ j in atTop, Periodic (garden w A F + garden w A F) (shade k) j := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((ready K L B).and
    (hw.and (quota_high.eventually (eventually_ge_atTop (16*k)))))
  filter_upwards [eventually_ge_atTop (2*(M+1))] with j hj
  obtain ⟨n,sn,hn,hi,hu⟩ := start_exists j (by omega)
  have he := epoch_gt j
  rw [pow_succ] at he
  obtain ⟨hr,hw',hq⟩ := hM n (by omega)
  refine ⟨n,hi,_,blanks_count hr.old (chart_covered hr.old) hk hq,?_⟩
  intro t hl ht hs
  by_contra hz
  have hl' : 3*4^n ≤ t := (Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by decide) hi)).trans hl
  have hu' := ht.trans_le (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hu))
  exact hs (reap ha hr.old (hf.at_start hr sn) hw' hl' hu' hz)

end Erdos749.Estuary
