import Erdos749.TaggedMates

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! Triangular linear shears. Two low operands let us undo each row
on the sum. One high operand fixes its remaining digits from its prefix. -/

variable (s : Scheme) {k l N : ℕ}

abbrev Table := ℕ → ℕ → s.K
abbrev Draw (N : ℕ) := Fin N → Fin N → s.K
def extend (w : s.Draw N) : s.Table := fun i j =>
  if hi : i < N then if hj : j < N then w ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def Y (w : s.Table) (i : ℕ) (a : s.Point k) : s.K :=
  s.z a i + ∑ j ∈ range i, w i j * s.z a j

def High (w : s.Table) (u v : s.Link k l) := ∀ i ∈ Ico l k, s.Y w i u.1 = s.Y w i v.1
def fibre (w : s.Table) (u : s.Link k l) := (s.mates u).filter (s.High w u)

variable {u v r : s.Link k l} {w : s.Table}
lemma mem_fibre : v ∈ s.fibre w u ↔ v ∈ s.links k l ∧ s.Low u v ∧ s.High w u v := by
  simp only [fibre,mates,mem_filter,and_assoc]

lemma Y_sum {i : ℕ} (prev : ∀ j < i,
    s.z u.1 j + s.z u.2 j = s.z v.1 j + s.z v.2 j)
    (he : s.Y w i u.1 + s.Y w i u.2 = s.Y w i v.1 + s.Y w i v.2) :
    s.z u.1 i + s.z u.2 i = s.z v.1 i + s.z v.2 i := by
  have hh : (∑ j ∈ range i, w i j * (s.z u.1 j + s.z u.2 j : s.K)) =
      ∑ j ∈ range i, w i j * (s.z v.1 j + s.z v.2 j : s.K) := by
    refine sum_congr rfl fun j hj => ?_
    rw [← Nat.cast_add,← Nat.cast_add,prev j (mem_range.mp hj)]
  simp only [mul_add,sum_add_distrib] at hh
  have hm : (↑(s.z u.1 i + s.z u.2 i) : s.K) = ↑(s.z v.1 i + s.z v.2 i) := by
    unfold Y at he
    rw [Nat.cast_add,Nat.cast_add]
    linear_combination he - hh
  simpa only [ZMod.val_natCast_of_lt (s.z2_p u.1 u.2 i),
    ZMod.val_natCast_of_lt (s.z2_p v.1 v.2 i)] using congrArg ZMod.val hm

lemma high_unique {a b : s.Point k} (ha : a ∈ s.pool k) (hb : b ∈ s.pool k)
    (hz : ∀ i < l, (s.z a i : s.K) = s.z b i)
    (hh : ∀ i ∈ Ico l k, s.Y w i a = s.Y w i b) : a = b := by
  have he (i) (hi : i < k) : (s.z a i : s.K) = s.z b i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hl : i < l
      · exact hz i hl
      have h := hh i (mem_Ico.mpr ⟨by omega,hi⟩)
      have hm : (∑ j ∈ range i, w i j * s.z a j) =
          ∑ j ∈ range i, w i j * s.z b j := by
        refine sum_congr rfl fun j hj => ?_
        rw [ih j (mem_range.mp hj) ((mem_range.mp hj).trans hi)]
      unfold Y at h
      rw [hm] at h
      exact add_right_cancel h
  apply s.z_inj ha hb
  intro i hi
  simpa only [ZMod.val_natCast_of_lt (s.z_p a i),ZMod.val_natCast_of_lt (s.z_p b i)]
    using congrArg ZMod.val (he i hi)

lemma fibre_unique (hv : v ∈ s.fibre w u) (hr : r ∈ s.fibre w u)
    (hz : ∀ i < l, (s.z v.1 i : s.K) = s.z r.1 i) : v = r := by
  obtain ⟨ha,hv,ht⟩ := s.mem_fibre.mp hv
  obtain ⟨hb,hr,hs⟩ := s.mem_fibre.mp hr
  have hh := s.high_unique (mem_product.mp ha).1 (mem_product.mp hb).1 hz
    (w := w) (fun i hi => (ht i hi).symm.trans (hs i hi))
  apply Prod.ext hh
  apply s.z_inj (mem_product.mp ha).2 (mem_product.mp hb).2
  intro i hi
  have he := (hv i hi).symm.trans (hr i hi)
  rw [hh] at he
  exact Nat.add_left_cancel he

end Erdos749.Tagged.Scheme
