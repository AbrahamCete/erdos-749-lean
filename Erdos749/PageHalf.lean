import Erdos749.PageBasis

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Page
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


def clean (z : Word a) := if z.val < 4^a/2 then 1 else 0

def half (a m : ℕ) : Word m := ((4^a/2:ℕ) : Word m)

lemma half_size (ha : 0 < a) : 2*(4^a/2) = 4^a :=
  Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 4)
    (dvd_pow_self _ ha.ne'))

lemma half_val (a : ℕ) : (half a a).val = 4^a/2 := by
  apply ZMod.val_natCast_of_lt
  exact Nat.div_lt_self (by positivity) (by decide)

lemma half_sub (ha : 0 < a) (x : Word a) : x - half a a = x + half a a := by
  have hh : half a a + half a a = 0 := by
    rw [half,← Nat.cast_add,← two_mul,half_size ha]
    exact CharP.cast_eq_zero _ _
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left hh]

lemma pass_formula (x y : Word a) :
    x.val+y.val=(x+y).val+4^a*pass x y := by
  unfold pass
  split
  · rename_i h
    rw [ZMod.val_add_of_le h,mul_one];omega
  rename_i h
  rw [ZMod.val_add_of_lt (by omega),mul_zero,add_zero]

lemma half_carries (ha : 0 < a) (x y : Word a) (he : pass x y ≠ clean (x+y)) :
    pass (x + half a a) (y - half a a) = clean (x+y) := by
  have hh := pass_formula x y
  unfold pass at hh
  have hm := half_size ha
  have hx := x.val_lt
  have hy := y.val_lt
  rw [half_sub ha y]
  unfold pass clean at he ⊢
  have hv := half_val a
  by_cases hg : 4^a ≤ x.val + y.val
  · rw [ite_eq_left hg,mul_one] at hh
    rw [ite_eq_left hg] at he
    have hu : 4^a/2 ≤ (x+y).val := le_of_not_gt fun h => he (ite_eq_left h).symm
    rw [ZMod.val_add_of_le (by omega : 4^a ≤ x.val+(half a a).val),
      ZMod.val_add_of_le (by omega : 4^a ≤ y.val+(half a a).val),ite_eq_right (not_lt.mpr hu)]
    exact ite_eq_right (by omega)
  rw [ite_eq_right hg,mul_zero] at hh
  rw [ite_eq_right hg] at he
  have hu : (x+y).val < 4^a/2 := of_not_not fun h => he (ite_eq_right h).symm
  rw [ZMod.val_add_of_lt (by omega : x.val+(half a a).val < 4^a),
    ZMod.val_add_of_lt (by omega : y.val+(half a a).val < 4^a),ite_eq_left hu]
  exact ite_eq_left (by omega)

def moves (a m : ℕ) := ({0,half a m,-half a m} : Finset (Word m))

def flex (a : ℕ) (S : Finset (Word m)) :=
  (moves a m).biUnion (Harbor.slide S)

lemma flex_zero {S : Finset (Word m)} {x : Word m} (a : ℕ) (hx : x ∈ S) :
    x ∈ flex a S := mem_biUnion.mpr ⟨0,mem_insert_self ..,Harbor.mem_slide.mpr (by simpa)⟩

lemma flex_sum {S T : Finset (Word m)} (ha : 0 < a) (hm : a ≤ m)
    (h : Covers S T) (z : Word m) :
    ∃ x ∈ flex a S, ∃ y ∈ flex a T, x+y=z ∧ pass (bot a x) (bot a y)=clean (bot a z) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h z
  rw [bot_sum hm]
  by_cases he : pass (bot a x) (bot a y) = clean (bot a x + bot a y)
  · exact ⟨x,flex_zero _ hx,y,flex_zero _ hy,rfl,he⟩
  refine ⟨x+half a m,mem_biUnion.mpr ⟨half a m,by simp [moves],Harbor.mem_slide.mpr
    (by simpa)⟩,y-half a m,mem_biUnion.mpr ⟨-half a m,by simp [moves],Harbor.mem_slide.mpr
    (by simpa)⟩,by abel,?_⟩
  rw [bot_sum hm,bot_sub hm,half,bot_cast hm]
  exact half_carries ha _ _ he

end Erdos749.Page
