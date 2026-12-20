import Erdos749.DialMark

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}
variable [Fact p.Prime]
variable {α β : Pair} {c₁ c₂ : Fin T}

def bucket (M R : ℕ) (x : ZMod p) :=
  (M*x.val/R,x.val%M.factorial)

def net (p M R : ℕ) := ((range (2*M^49)) ×ˢ (range M.factorial)).image
  (invFun (bucket M R : ZMod p → Pair))

lemma net_size (p M R : ℕ) (hM : 1024 ≤ M) :
    (net p M R).card ≤ M^(2*M) := by
  apply card_image_le.trans
  rw [card_product,card_range,card_range]
  calc
    _ ≤ M*M^49*M^M := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
      (Nat.factorial_le_pow M)
    _ = M^(50+M) := by rw [pow_add,show M^50=M*M^49 by ring]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

namespace Layout
variable (h : Layout p M R T)
include h

lemma net_covers (x : ZMod p) :
    ∃ y ∈ net p M R, bucket M R x = bucket M R y := by
  refine ⟨_,mem_image.mpr ⟨bucket M R x,?_,rfl⟩,apply_invFun_apply.symm⟩
  apply mem_product.mpr
  refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul h.rpos).mpr ?_),
    mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos M))⟩
  calc
    M*x.val < M*p := Nat.mul_lt_mul_of_pos_left x.val_lt h.pos
    _ ≤ M*(2*M^48*R) := Nat.mul_le_mul_left _ h.dense
    _ = 2*M^49*R := by ring

lemma bucket_left (ha : α ∈ ratios M) (hxy : y.val ≤ x.val)
    (he : bucket M R x = bucket M R y) : Short R (ray x α - ray y α) := by
  obtain ⟨⟨_,ha⟩,⟨hj,hb⟩,_⟩ := factors ha
  obtain ⟨he,hf⟩ := Prod.mk.inj he
  have hh : M*(x.val-y.val) ≤ R := by
    have hu := Nat.lt_mul_div_succ (M*x.val) h.rpos
    rw [he,mul_add,mul_one] at hu
    rw [Nat.mul_sub]
    have := Nat.mul_div_le (M*y.val) R
    omega
  have hd := (Nat.modEq_iff_dvd' hxy).mp
    (Nat.ModEq.of_dvd (Nat.dvd_factorial hj hb) hf.symm)
  obtain ⟨k,hk⟩ := hd
  have hu : α.1*k ≤ R := by
    rw [hk] at hh
    apply le_trans (Nat.mul_le_mul_right _ ha)
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hj)) hh
  have hw : x-y = (α.2:ZMod p)*k := by
    rw [← Nat.cast_mul,← hk,Nat.cast_sub hxy,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have hw' : ray x α - ray y α = ((α.1*k:ℕ):ZMod p) := by
    rw [ray,ray,← mul_sub,hw,slope,Nat.cast_mul]
    field_simp [h.nonzero hj hb]
  rw [hw']
  exact Short.nat _ hu

lemma net_close (ha : α ∈ ratios M) (he : bucket M R x = bucket M R y) :
    Short R (ray x α - ray y α) := by
  rcases le_total y.val x.val with hl|hr
  · exact h.bucket_left ha hl he
  exact (h.bucket_left ha hr he.symm).swap

end Layout

end Erdos749.Dial
