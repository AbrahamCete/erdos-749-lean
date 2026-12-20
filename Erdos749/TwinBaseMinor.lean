import Erdos749.CascadeBase
import Erdos749.ShearSphere

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! A spherical auxiliary alphabet in the common fixed field.
The field is larger than two products of its raw digits. -/

variable {l p A : ℕ} {u v w : Word} {x y z : Link}

def radius (l : ℕ) (u : Word) := ∑ i ∈ range l, u i ^ 2
def delta (u v : Word) (i : ℕ) : ℤ := v i - (u i:ℤ)
def det (u v w : Word) (i j : ℕ) : ℤ :=
  delta u v i * delta u w j - delta u w i * delta u v j

lemma radius_cast (l u) : (radius l u:ℤ) = ∑ i ∈ range l, (u i:ℤ)^2 := by
  simp [radius]

lemma line (hv : radius l u = radius l v) (hw : radius l u = radius l w)
    (α β : ℤ) (h : ∀ i < l, α*delta u w i = β*delta u v i) :
    β*(β-α)*(∑ i ∈ range l, delta u v i ^ 2) = 0 := by
  have he := sum_congr (s₁ := range l) (s₂ := range l) rfl
    (fun i hi => Shear.square_line α β (u i) (v i) (w i) (h i (mem_range.mp hi)))
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_sub_distrib,sum_sub_distrib,← radius_cast,← radius_cast,← radius_cast,hv.symm,hw.symm] at he
  simpa [delta] using he.symm

lemma short_eq (hu : Short l A u) (hv : Short l A v) (he : ∀ i < l, u i = v i) :
    u = v := by
  funext i
  by_cases hi : i < l
  · exact he _ hi
  rw [hu.2 _ (by omega),hv.2 _ (by omega)]

lemma independent (hu : Short l A u) (hv : Short l A v) (hw : Short l A w)
    (hb : radius l u = radius l v) (hc : radius l u = radius l w)
    (hab : u ≠ v) (hac : u ≠ w) (hbc : v ≠ w) :
    ∃ i < l, ∃ j < l, det u v w i j ≠ 0 := by
  have he : ¬ ∀ i < l, u i = v i := fun he => hab (short_eq hu hv he)
  push Not at he
  obtain ⟨i,hi,huv⟩ := he
  let α := delta u v i
  let β := delta u w i
  have hp : α ≠ 0 := by unfold α delta; omega
  by_contra! h
  have hs (j : ℕ) (hj : j < l) : α*delta u w j = β*delta u v j := sub_eq_zero.mp (h i hi j hj)
  have hh : β ≠ 0 := by
    intro hz
    refine hac (short_eq hu hw fun j hj => ?_)
    have := (mul_eq_zero.mp (by simpa [hz] using hs j hj : α*delta u w j = 0)).resolve_left hp
    unfold delta at this
    omega
  have hr : β-α ≠ 0 := by
    intro hz
    refine hbc (short_eq hv hw fun j hj => ?_)
    have he := hs j hj
    rw [sub_eq_zero.mp hz] at he
    have := mul_left_cancel₀ hp he
    unfold delta at this
    omega
  have hq : 0 < ∑ j ∈ range l, delta u v j ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_range.mpr hi,sq_pos_of_ne_zero hp⟩
  exact mul_ne_zero (mul_ne_zero hh hr) hq.ne' (line hb hc α β hs)

lemma minor (hu : Short l A u) (hv : Short l A v) (hw : Short l A w)
    (hp : A*A*2 ≤ p) {i j : ℕ} (hi : i < l) (hj : j < l)
    (he : det u v w i j ≠ 0) : (det u v w i j : ZMod p) ≠ 0 := by
  have hb (a b) (ha : Short l A a) (hc : Short l A b) {t} (ht : t < l) :
      (delta a b t).natAbs < A := by
    have := ha.1 t ht
    have := hc.1 t ht
    unfold delta
    omega
  have h₁ := Nat.mul_lt_mul_of_lt_of_lt (hb u v hu hv hi) (hb u w hu hw hj)
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt (hb u w hu hw hi) (hb u v hu hv hj)
  have hd : (det u v w i j).natAbs < p := by
    unfold det
    apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    omega
  intro hz
  have hh := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  rw [Int.natAbs_natCast] at hh
  exact hd.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr he) hh)

end Erdos749.Cascade.TwinBase
