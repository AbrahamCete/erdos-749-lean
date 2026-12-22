import Erdos749.CoralFusion
import Erdos749.TridentBridge

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

open Orchard

/-- Additive labelling of the nonzero field elements. -/
structure Cyclic (m R : ℕ) where
  w : ZMod R → F
  add : ∀ i j, w (i+j) = w i * w j
  nz : ∀ i, w i ≠ 0
  home : ∀ i, w i ∈ cell 3 m
  inj : Function.Injective w
  onto : ∀ x ∈ cell 3 m, x ≠ 0 → ∃ j, w j = x

namespace Cyclic
variable (c : Cyclic m R)

lemma zero : c.w 0 = 1 :=
  mul_left_cancel₀ (c.nz 0) (by rw [mul_one,← c.add,add_zero])

lemma neg (i : ZMod R) : c.w (-i) = (c.w i)⁻¹ := by
  apply mul_left_cancel₀ (c.nz i)
  rw [← c.add,add_neg_cancel,c.zero,mul_inv_cancel₀ (c.nz _)]

lemma sub (i j : ZMod R) : c.w (i-j) = c.w i / c.w j := by
  rw [sub_eq_add_neg, c.add, c.neg,div_eq_mul_inv]

lemma natural (a : ℕ) : c.w a = c.w 1 ^ a := by
  induction a with
  | zero => rw [Nat.cast_zero,pow_zero,c.zero]
  | succ a ih => rw [Nat.cast_succ,c.add,ih,pow_succ]

lemma eq_one {x : ZMod R} : c.w x = 1 ↔ x = 0 := by
  rw [← c.zero]; exact c.inj.eq_iff

lemma times (x : ZMod R) (k : ℕ) : c.w (k • x) = c.w x ^ k := by
  induction k with
  | zero => rw [zero_smul,pow_zero,c.zero]
  | succ k ih => rw [succ_nsmul,c.add,ih,pow_succ]

theorem make (hm : 0 < m) (hr : R = 3^m-1) : Nonempty (Cyclic m R) := by
  obtain ⟨a,hn,ha,hk,hi⟩ := generator hm
  let : NeZero R := ⟨by
    have := one_lt_pow₀ (by decide : 1 < 3) hm.ne'
    omega⟩
  let f (i : ZMod R) := a ^ i.val
  have hf : Function.Injective f := by
    intro i j h
    exact ZMod.val_injective R (hi _ _ (hr ▸ i.val_lt) (hr ▸ j.val_lt) h)
  have he (i : ZMod R) : f i ≠ 0 ∧ f i ∈ cell 3 m :=
    ⟨pow_ne_zero _ hn,Subfield.pow_mem _ ha _⟩
  refine ⟨⟨f,?_,fun i => (he i).1,fun i => (he i).2,hf,?_⟩⟩
  · intro i j
    unfold f
    rw [ZMod.val_add,← pow_add]
    apply pow_eq_pow_of_modEq _ (show a^R = 1 by rw [hr,hk])
    exact Nat.mod_mod _ _
  · intro x hx hh
    obtain ⟨X,hc,hy⟩ := circle hm
    have h : univ.image f = X := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i,-,rfl⟩ := mem_image.mp hx
        exact (hy _).mpr (he i)
      · rw [card_image_of_injective _ hf,card_univ,ZMod.card,hc,hr]
    have h' := (hy x).mpr ⟨hh,hx⟩
    rw [← h] at h'
    simpa using h'

end Cyclic

end Erdos749.Coral
