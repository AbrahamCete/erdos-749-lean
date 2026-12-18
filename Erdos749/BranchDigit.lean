import Erdos749.BranchGrowth
import Erdos749.ProjectionTruncation

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
A prefix hierarchy may replace a level by an arbitrary subset of a
bounded number of copies of its predecessor, with an arbitrary common
dilation. This forces subpower growth. Ordinary deletion of the least
significant digit is a special case.
-/

variable {A : Set ℕ} {u : ℕ}

def levels (A : Set ℕ) (p j : ℕ) := box A (p^j)

lemma hierarchy_bound (hp : 1 < p) (hq : 0 < q)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hb : Branch (levels A p) q) (hu : 0 < u) :
    ∃ B : ℕ, ∀ j, (levels A p j).card ^ u ≤ B*p^j := by
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  obtain ⟨v,hv⟩ := pow_unbounded_of_one_lt (q^2) hp
  have hv' : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hv
    exact (Nat.not_lt.mpr (Nat.one_le_pow _ _ hq)) hv
  obtain ⟨B,hB⟩ := branch_subexponential hq hb (fun _ => cap_boxes hc hC _) (Nat.mul_pos hu hv')
  refine ⟨B,fun j => ?_⟩
  apply (Nat.pow_le_pow_iff_left hv'.ne').mp
  rw [← pow_mul,mul_pow,← pow_mul p,mul_comm j,pow_mul p]
  exact (hB j).trans (Nat.mul_le_mul (Nat.le_self_pow hv'.ne' _)
    (Nat.pow_le_pow_left hv.le _))

lemma level_interpolation (hp : 1 < p) (hu : 0 < u) {B : ℕ}
    (hB : ∀ j, (levels A p j).card ^ u ≤ B*p^j) :
    ∃ K : ℕ, ∀ n, (box A n).card ^ u ≤ K*n := by
  refine ⟨B*p,fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn,box,zero_pow hu.ne']
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near (Nat.one_le_iff_ne_zero.mpr hn) hp
  have he : box A n ⊆ levels A p (j+1) := filter_subset_filter _ (range_mono h₂.le)
  refine ((Nat.pow_le_pow_left (card_le_card he) _).trans (hB _)).trans ?_
  rw [pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_left _ h₁

theorem hierarchy_subpower (hp : 1 < p) (hq : 0 < q)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hb : Branch (levels A p) q) (hu : 0 < u) :
    ∃ K : ℕ, ∀ n, (box A n).card ^ u ≤ K*n := by
  obtain ⟨B,hB⟩ := hierarchy_bound hp hq h hb hu
  exact level_interpolation hp hu hB

lemma subpower_zero (A : Set ℕ) {K : ℕ} (h : ∀ n, (box A n).card ^ 3 ≤ K*n) :
    Tendsto (fun N => (A+A).partialDensity Set.univ N) atTop (nhds 0) := by
  simp only [partial_eq]
  refine geometric_zero (by decide : 1 < 2) (by decide : 2 < 3)
    (preCount_nn _) ((K:ℝ)^2) (sq_nonneg _) ?_
  intro n s hn
  have hh : (box A n).card ≤ K*2^s := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow,← pow_mul,mul_comm s,pow_mul]
    exact (h n).trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 3 ≠ 0) _) hn)
  refine (sumset_upper A n).trans ?_
  have ht : preCount A n ≤ (K:ℝ) * 2^s := by unfold preCount; exact_mod_cast hh
  exact (pow_le_pow_left₀ (preCount_nn A n) ht 2).trans_eq
    (by rw [mul_pow,← pow_mul,mul_comm s,pow_mul,Nat.cast_ofNat])

def ClosedUnderDivision (A : Set ℕ) (p : ℕ) := ∀ x ∈ A, x / p ∈ A

lemma high_branch (hp : 0 < p) (h : ClosedUnderDivision A p) : Branch (levels A p) p := by
  intro j
  refine ⟨p,range p,(card_range _).le,?_⟩
  intro x hx
  obtain ⟨hl,ha⟩ := mem_box.mp hx
  rw [pow_succ] at hl
  have ht := (Nat.div_lt_iff_lt_mul hp).mpr hl
  exact Finset.mem_add.mpr ⟨_,mem_image_of_mem _ (mem_box.mpr ⟨ht,h _ ha⟩),x%p,
    mem_range.mpr (Nat.mod_lt _ hp),Nat.div_add_mod _ _⟩

theorem division_subpower (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hm : ClosedUnderDivision A p) (hu : 0 < u) :
    ∃ K : ℕ, ∀ n, (box A n).card ^ u ≤ K*n :=
  hierarchy_subpower hp (by omega : 0 < p) h (high_branch (by omega) hm) hu

theorem division_zero (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hm : ClosedUnderDivision A p) : (A+A).upperDensity = 0 := by
  obtain ⟨_,he⟩ := division_subpower hp h hm (by decide : 0 < 3)
  exact (subpower_zero A he).limsup_eq

end Erdos749.Projection
